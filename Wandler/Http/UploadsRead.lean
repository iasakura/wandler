/-
Reading a body in parts, as it arrives.

`ChunkState.Step` (`Wandler/Http/Incremental.lean`) says that reading goes on from a state of a
chunked body as from another. `Goes` says this also of the data that has arrived (`arrived`), which
the history shows of a request that is not complete (`arrivedChunks`). `PartsRead` is `ChunksRead`
with that. So what has been read is always the beginning of what has arrived
(`PartsRead.arriving`).
-/
module

public import Wandler.Http.UploadsFacts

@[expose] public section

namespace Wandler

/-- `arrivedChunksFuel` with enough fuel does not depend on how much it is. -/
theorem arrivedChunksFuel_eq {fuel fuel' : Nat} {before bs : Bytes} (h : bs.length < fuel)
    (h' : bs.length < fuel') :
    arrivedChunksFuel fuel before bs = arrivedChunksFuel fuel' before bs := by
  induction fuel generalizing fuel' before bs with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    rw [arrivedChunksFuel, arrivedChunksFuel]
    cases hcut : cutCrlf bs with
    | none => rfl
    | some found =>
      obtain ⟨line, rest⟩ := found
      have whole := congrArg List.length (cutCrlf_some hcut)
      simp only [List.length_append, show crlf.length = 2 from rfl] at whole
      dsimp only
      cases readChunkSize line with
      | none => rfl
      | some size =>
        dsimp only
        split
        · rfl
        · exact ih (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)

namespace ChunkState

/-- The data that has arrived of a chunked body, when it has been read up to the state `c` and `bs`
follows. -/
def arrived (c : ChunkState) (bs : Bytes) : Bytes :=
  if c.ended then c.data
  else if c.size = 0 then arrivedChunksFuel (bs.length + 1) c.data bs
  else if bs.length < c.size + 2 then c.data ++ bs.take c.size
  else arrivedChunksFuel (bs.length + 1) (c.data ++ bs.take c.size) (bs.drop (c.size + 2))

/-- What has been read has arrived. -/
theorem data_arrived (c : ChunkState) (bs : Bytes) : c.data <+: c.arrived bs := by
  unfold arrived
  split
  · exact List.prefix_refl _
  · split
    · exact arrivedChunksFuel_before _ _ _
    · split
      · exact List.prefix_append _ _
      · exact (List.prefix_append _ _).trans (arrivedChunksFuel_before _ _ _)

/-- Whatever arrives after `bs`, the body is read from the state `c` at `bs` as from the state `next`
at `rest`, and the same data has arrived. -/
structure Goes (maxBody : Nat) (c : ChunkState) (bs : Bytes) (next : ChunkState) (rest : Bytes) :
    Prop where
  step : c.Step maxBody bs next rest
  arrived : ∀ x : Bytes, c.arrived (bs ++ x) = next.arrived (rest ++ x)

theorem readLine_cut {left : Nat} {bs line rest : Bytes} (h : readLine left bs = .done line rest) :
    cutCrlf bs = some (line, rest) := by
  unfold readLine at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · split at h <;> cases h

/-- The first line of a chunk. -/
theorem goes_size {maxBody left size : Nat} {data bs line rest : Bytes}
    (hline : readLine left bs = .done line rest) (hsize : readChunkSize line = some size)
    (hmax : data.length + size ≤ maxBody) :
    Goes maxBody ⟨false, 0, left, data⟩ bs
      ⟨decide (size = 0), size, left - (line.length + 2), data⟩ rest := by
  refine ⟨step_size hline hsize hmax, fun x => ?_⟩
  have cut := cutCrlf_append x (readLine_cut hline)
  simp only [arrived, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  rw [arrivedChunksFuel, cut]
  simp only [hsize]
  by_cases last : size = 0
  · rw [ite_eq_left (.inl last), ite_eq_left last, last, List.take_zero, List.append_nil]
  · rw [ite_eq_right last, ite_eq_right last]
    by_cases short : (rest ++ x).length < size + 2
    · rw [ite_eq_left (.inr short), ite_eq_left short]
    · rw [ite_eq_right (by omega), ite_eq_right short]
      have whole := congrArg List.length (cutCrlf_some cut)
      simp only [List.length_append, show crlf.length = 2 from rfl] at whole short
      exact arrivedChunksFuel_eq (by simp only [List.length_drop, List.length_append]; omega)
        (by simp only [List.length_drop, List.length_append]; omega)

/-- A part of the data of a chunk, and not all of it. -/
theorem goes_part {maxBody size left : Nat} {data part rest : Bytes} (less : part.length < size) :
    Goes maxBody ⟨false, size, left, data⟩ (part ++ rest)
      ⟨false, size - part.length, left, data ++ part⟩ rest := by
  have h1 : size ≠ 0 := by omega
  have h2 : size - part.length ≠ 0 := by omega
  have take (x : Bytes) : (part ++ x).take size = part ++ x.take (size - part.length) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
  have drop (x : Bytes) (k : Nat) :
      (part ++ x).drop (size + k) = x.drop (size - part.length + k) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show size + k - part.length = size - part.length + k by omega]
  constructor
  · intro x
    simp only [read, Bool.false_eq_true, ↓reduceIte, h1, h2, readData]
    have here := drop (rest ++ x) 0
    rw [Nat.add_zero, Nat.add_zero] at here
    rw [List.append_assoc, here, drop, take, ← List.append_assoc data]
    by_cases short : (rest ++ x).length < size - part.length + 2
    · rw [ite_eq_left short, ite_eq_left (by simp only [List.length_append] at short ⊢; omega)]
    · rw [ite_eq_right short, ite_eq_right (by simp only [List.length_append] at short ⊢; omega)]
  · intro x
    simp only [arrived, Bool.false_eq_true, ↓reduceIte, h1, h2]
    rw [List.append_assoc, take, drop, ← List.append_assoc data]
    by_cases short : (rest ++ x).length < size - part.length + 2
    · rw [ite_eq_left short, ite_eq_left (by simp only [List.length_append] at short ⊢; omega)]
    · rw [ite_eq_right short, ite_eq_right (by simp only [List.length_append] at short ⊢; omega)]
      exact arrivedChunksFuel_eq (by simp only [List.length_drop, List.length_append]; omega)
        (by simp only [List.length_drop, List.length_append]; omega)

/-- The data of a chunk. -/
theorem goes_data {maxBody left : Nat} {data chunk after : Bytes} (hchunk : chunk.length ≠ 0) :
    Goes maxBody ⟨false, chunk.length, left, data⟩ (chunk ++ (crlf ++ after))
      ⟨false, 0, left - 2, data ++ chunk⟩ after := by
  refine ⟨step_data hchunk, fun x => ?_⟩
  have two : crlf.length = 2 := rfl
  simp only [arrived, Bool.false_eq_true, ↓reduceIte, hchunk]
  rw [ite_eq_right (by simp only [List.length_append, two]; omega), List.append_assoc,
    List.take_left, ← List.drop_drop, List.drop_left, List.append_assoc,
    show List.drop 2 (crlf ++ (after ++ x)) = after ++ x from rfl]
  exact arrivedChunksFuel_eq (by simp only [List.length_append]; omega) (by omega)

/-- Lines after the last chunk. -/
theorem goes_trailers {maxBody left left' : Nat} {data bs rest : Bytes}
    (h : ∀ x : Bytes, readTrailers left data (bs ++ x) = readTrailers left' data (rest ++ x)) :
    Goes maxBody ⟨true, 0, left, data⟩ bs ⟨true, 0, left', data⟩ rest :=
  ⟨fun x => by simp only [read, ↓reduceIte]; exact h x, fun x => by simp only [arrived, ↓reduceIte]⟩

end ChunkState

variable {limits : Limits}

/-- `bs` starts with the head of the request `r`, and then with a part of a chunked body. It has been
read up to the state `c`, and `buf` follows. `c.data` is the beginning of the data that has
arrived. -/
def PartsRead (limits : Limits) (bs : Bytes) (r : Request) (c : ChunkState) (buf : Bytes) : Prop :=
  ChunksRead limits bs r c buf ∧ ∃ rest, HeadRead limits bs r .chunked rest ∧
    ∀ x : Bytes, c.arrived (buf ++ x) = arrivedChunks (rest ++ x)

theorem HeadRead.partsRead {bs rest : Bytes} {r : Request}
    (h : HeadRead limits bs r .chunked rest) : PartsRead limits bs r (.start limits) rest :=
  ⟨h.chunksRead, rest, h, fun _ => rfl⟩

namespace PartsRead
variable {bs buf : Bytes} {r : Request} {c : ChunkState}

theorem append (h : PartsRead limits bs r c buf) (d : Bytes) :
    PartsRead limits (bs ++ d) r c (buf ++ d) := by
  obtain ⟨read, rest, head, arrived⟩ := h
  exact ⟨read.append d, rest ++ d, head.append d, fun x => by
    rw [List.append_assoc, List.append_assoc]; exact arrived _⟩

theorem next (h : PartsRead limits bs r c buf) {c' : ChunkState} {buf' : Bytes}
    (goes : c.Goes limits.body buf c' buf') : PartsRead limits bs r c' buf' := by
  obtain ⟨read, rest, head, arrived⟩ := h
  exact ⟨read.next goes.step, rest, head, fun x => (goes.arrived x).symm.trans (arrived x)⟩

end PartsRead

/-- The history shows a request that is arriving as soon as its head has been read. -/
theorem HeadRead.arriving {bs rest got : Bytes} {r : Request} {kind : BodyKind}
    (h : HeadRead limits bs r kind rest) (more : parseRequest limits bs = .more)
    (begins : got <+: arrivedContent kind rest) :
    ∃ now, Wandler.arriving limits bs = some now ∧ { r with body := got }.Begins now :=
  ⟨_, arriving_eq h more, rfl, begins⟩

/-- What has been read of a chunked body is the beginning of what the history shows. -/
theorem PartsRead.arriving {bs buf : Bytes} {r : Request} {c : ChunkState}
    (h : PartsRead limits bs r c buf) (more : parseRequest limits bs = .more) :
    ∃ now, Wandler.arriving limits bs = some now ∧ { r with body := c.data }.Begins now := by
  obtain ⟨-, rest, head, arrived⟩ := h
  refine head.arriving more ?_
  have := arrived []
  rw [List.append_nil, List.append_nil] at this
  show c.data <+: arrivedChunks rest
  exact this ▸ c.data_arrived buf

end Wandler
