/-
The ghost steps of a connection whose client chooses the version, until it has chosen, for a server
  whose
handlers read bodies while they arrive.

* `uploads_undecided`: what the owner gets when octets arrive, as long as they do not say the version.
* `upload1_start`: they say HTTP/1.1. The owner goes on with `ownUpload1`, and has `queued` for the
  requests
  that have arrived.
* `uploadConn_start`: they say HTTP/2. The owner goes on with `ownUploadConn`. It has read nothing
  after the
  preface.
-/
module

public import Wandler.Framework.UploadSteps
public import Wandler.Framework.StepsUploadsConn
public import Wandler.Http.VersionsUploadsStart

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)
variable (bodies : GName)

/-- Receiving on a connection on which the server has sent nothing, and whose version is not known. -/
theorem uploads_undecided (unique : hpack.Unique) (c : Conn) (own : List NetEvent)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ data, .send c data ∉ own)
    (undecided : versionOf (received c own) = .undecided) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownOctets γ.conns c own ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ ownOctets γ.conns c own) ∧
       (∀ d, £ 1 -∗ tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ ownOctets γ.conns c (own ++ [.recv c d]) ∗
         [∗list] _k ↦ e ∈ versionUploadsAt limits hpack own (.recv c d), C.brings γ e)) :=
  uploadAll_recv limits hpack C γ c own fun _ d isOwn wf =>
    mayArriveAll_undecided unique isOwn wf single silent undecided d

omit [HasExt tcpExt] in
/-- On a connection of HTTP/1.1 on which the server has sent nothing, what has arrived gives `queued`
  for each
request. -/
theorem uploads_given_all (c : Conn) (own : List NetEvent) (single : ∀ e ∈ own, e.carries c = true)
    (silent : ∀ data, .send c data ∉ own) :
    ([∗list] _k ↦ e ∈ uploadsOf limits own, C.brings γ e) ⊢
      [∗list] k ↦ m ∈ requests limits (received c own), C.toUpload.toStream.given ⟨c, 0 + k⟩ m := by
  induction own using snocInduction with
  | nil =>
    rw [show requests limits (received c []) = [] from messages_more parseRequest_stable
      parseRequest_nil]
    iintro -
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | snoc own e ih =>
    have before : ∀ x ∈ own, x.carries c = true := fun x mem => single x (List.mem_append_left _ mem)
    have silentBefore : ∀ data, .send c data ∉ own := fun data mem =>
      silent data (List.mem_append_left _ mem)
    have carries := single e (by simp)
    cases e with
    | accept c' => cases carries
    | close c' => cases carries
    | send c' data =>
      cases NetEvent.conn_of_carries carries
      exact absurd (List.mem_append_right _ (List.mem_singleton.2 rfl)) (silent data)
    | recv c' data =>
      obtain rfl : c' = c := NetEvent.conn_of_carries carries
      have grown : requests limits (received c' (own ++ [.recv c' data])) =
          requests limits (received c' own) ++ newRequests limits (received c' own) data := by
        rw [show received c' (own ++ [.recv c' data]) = received c' own ++ data by
          simp [received_append, received]]
        obtain ⟨new, isNew, -⟩ := messages_append (parseRequest_stable (limits := limits))
          (received c' own) data
        unfold requests newRequests
        rw [isNew, List.drop_left]
      rw [uploadsOf_snoc, grown]
      iintro H
      icases BigSepL.bigSepL_append.1 $$ H with ⟨Hold, Hnew⟩
      ihave Hold := ih before silentBefore $$ Hold
      ihave Hnew := uploads_given limits C γ c' own data $$ Hnew
      iapply BigSepL.bigSepL_append.2
      iframe Hold
      have shift : ∀ k, 0 + (k + (requests limits (received c' own)).length) =
          (requests limits (received c' own)).length + k := fun k => by omega
      simp only [shift]
      iexact Hnew

omit [HasExt tcpExt] in
/-- The octets `data` say that the client speaks HTTP/1.1. -/
theorem upload1_start (c : Conn) (own : List NetEvent) (data : Bytes)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ sent, .send c sent ∉ own)
    (before : versionOf (received c own) = .undecided)
    (after : versionOf (received c own ++ data) = .http1) :
    ownOctets γ.conns c (own ++ [.recv c data]) ∗
      ([∗list] _k ↦ e ∈ versionUploadsAt limits hpack own (.recv c data), C.brings γ e) ⊢
      ownUpload1 limits γ c (received c own ++ data) [] ∗
        [∗list] k ↦ m ∈ requests limits (received c own ++ data),
          C.toUpload.toStream.given ⟨c, 0 + k⟩ m := by
  have all : ∀ e ∈ own ++ [.recv c data], e.carries c = true := fun e mem => by
    rcases List.mem_append.1 mem with old | new
    · exact single e old
    · rw [List.mem_singleton.1 new]; simp [NetEvent.carries]
  have silentAll : ∀ sent, .send c sent ∉ own ++ [.recv c data] := fun sent mem => by
    rcases List.mem_append.1 mem with old | new
    · exact silent sent old
    · cases List.mem_singleton.1 new
  have grown : received c (own ++ [.recv c data]) = received c own ++ data := by
    simp [received_append, received]
  have adds : versionUploadsAt limits hpack own (.recv c data) =
      uploadsOf limits (own ++ [.recv c data]) := by
    unfold versionUploadsAt
    dsimp only [NetEvent.conn]
    rw [before, grown, after]
  rw [adds, ← grown]
  iintro ⟨Hc, Hgiven⟩
  isplitl [Hc]
  · unfold ownUpload1 ownHttp1With
    iexists own ++ [.recv c data], own ++ [.recv c data]
    iframe Hc
    ipureintro
    refine ⟨rfl, sent_of_no_send silentAll, by rw [grown]; exact after, settled_silent all silentAll,
      ?_⟩
    show none ∉ responses _ []
    rw [responses_nil]; simp
  · iapply uploads_given_all limits C γ c _ all silentAll $$ Hgiven

omit [HasExt tcpExt] in
/-- The octets `data` complete the preface of a client that speaks HTTP/2. -/
theorem uploadConn_start (unique : hpack.Unique) (c : Conn) (own : List NetEvent) (data : Bytes)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ sent, .send c sent ∉ own)
    (before : versionOf (received c own) = .undecided)
    (after : versionOf (received c own ++ data) = .http2) :
    ownOctets γ.conns c (own ++ [.recv c data]) ∗
      ([∗list] _k ↦ e ∈ versionUploadsAt limits hpack own (.recv c data), C.brings γ e) ⊢
      ownUploadConn limits hpack C γ bodies c (H2.Reading.start hpack)
        ((received c own ++ data).drop H2.clientPreface.length) [] := by
  have all : ∀ e ∈ own ++ [.recv c data], e.carries c = true := fun e mem => by
    rcases List.mem_append.1 mem with old | new
    · exact single e old
    · rw [List.mem_singleton.1 new]; simp [NetEvent.carries]
  have grown : received c (own ++ [.recv c data]) = received c own ++ data := by
    simp [received_append, received]
  obtain ⟨⟨uploading, uploads⟩, run⟩ : ∃ run, runOf limits hpack c (own ++ [.recv c data]) = run :=
    ⟨_, rfl⟩
  obtain ⟨⟨behind, hears⟩, stream, knows, clean, adds⟩ :=
    uploading_start unique single silent before after run
  rw [adds]
  iintro ⟨Hc, Hgiven⟩
  ihave Hgiven := brings_streamIn C γ uploads $$ Hgiven
  rw [stream, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
  unfold ownUploadConn
  iexists uploading, uploads, H2.Reading.start hpack, fun _ => none, ∅
  iframe Hgiven
  isplitl [Hc]
  · unfold ownUploads2
    iexists own ++ [.recv c data]
    iframe Hc
    ipureintro
    exact ⟨{ single := all
             version := by rw [grown]; exact after
             knows := by rw [run]; exact knows
             clean := by rw [run]; exact clean }, run⟩
  isplitr
  · ipureintro; exact ⟨behind, hears⟩
  · iapply BigSepM.bigSepM_empty.2
    iempintro

end steps

end Wandler
