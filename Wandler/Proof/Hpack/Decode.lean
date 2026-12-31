/-
The Go decoder accepts the blocks that the specification accepts (`Wandler/Http/Hpack/Spec.lean`), and
reads what they say.
-/
module

public import Wandler.Proof.Hpack.Read
public import Wandler.Proof.Hpack.Table

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem length_le_listSize (entries : List Wandler.Field) :
    entries.length ≤ Hpack.listSize entries := by
  induction entries with
  | nil => simp
  | cons field entries ih =>
    simp only [Hpack.listSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    simp only [Hpack.entrySize]
    omega

/-- No entry has an index that `readInteger` refuses. -/
theorem lookup_large {table : Hpack.Table} (h : Hpack.listSize table.entries ≤ Hpack.maxTable)
    {index : Nat} (hindex : 2 ^ 63 ≤ index) : table.lookup index = none := by
  have := length_le_listSize table.entries
  rw [Hpack.maxTable] at h
  rw [lookup_dynamic (by omega), List.getElem?_eq_none (by omega)]

theorem entrySize_static {field : Wandler.Field} (h : field ∈ Hpack.staticTable) :
    Hpack.entrySize field ≤ Hpack.maxTable := by
  have : Hpack.staticTable.all (fun field => Hpack.entrySize field ≤ Hpack.maxTable) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 this field h)

theorem entrySize_le_listSize {field : Wandler.Field} {entries : List Wandler.Field}
    (h : field ∈ entries) : Hpack.entrySize field ≤ Hpack.listSize entries := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  rw [listSize_append, Hpack.listSize, Hpack.listSize, List.map_cons, List.sum_cons]
  omega

theorem entrySize_lookup {table : Hpack.Table} (h : Hpack.listSize table.entries ≤ Hpack.maxTable)
    {index : Nat} {field : Wandler.Field} (hfield : table.lookup index = some field) :
    Hpack.entrySize field ≤ Hpack.maxTable := by
  rw [Hpack.Table.lookup] at hfield
  split at hfield
  · cases hfield
  · rcases List.mem_append.1 (List.mem_of_getElem? hfield) with h' | h'
    · exact entrySize_static h'
    · exact Nat.le_trans (entrySize_le_listSize h') h

/-- The tables that the decoder of a server can have. -/
def _root_.Wandler.Hpack.Table.Fits (table : Hpack.Table) : Prop :=
  Hpack.listSize table.entries ≤ table.maxSize ∧ table.maxSize ≤ Hpack.maxTable

theorem Fits.insert {table : Hpack.Table} (h : table.Fits) (field : Wandler.Field) :
    (table.insert field).Fits := by
  refine ⟨?_, h.2⟩
  rw [Hpack.Table.insert]
  dsimp only
  split
  · have := listSize_evict_le (table.maxSize - Hpack.entrySize field) table.entries
    rw [Hpack.listSize, List.map_cons, List.sum_cons]
    rw [Hpack.listSize] at this
    omega
  · exact Nat.zero_le _

theorem readFields_cons {table after : Hpack.Table} {octet : Byte} {tail : Bytes}
    {fields : List Wandler.Field}
    (h : Hpack.readFields table (octet :: tail) = some (fields, after)) :
    ∃ field table' rest fields', Hpack.readField table (octet :: tail) = some (field, table', rest) ∧
      fields = field :: fields' := by
  rw [Hpack.readFields, ite_eq_right (by simp)] at h
  split at h
  · cases h
  · next field table' rest h' =>
    obtain ⟨⟨fields', _⟩, _, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact ⟨field, table', rest, fields', h', rfl⟩

theorem readFields_step {table table' : Hpack.Table} {octet : Byte} {tail rest : Bytes}
    {field : Wandler.Field}
    (h : Hpack.readField table (octet :: tail) = some (field, table', rest)) :
    Hpack.readFields table (octet :: tail) =
      (Hpack.readFields table' rest).map fun (fields, after) => (field :: fields, after) := by
  rw [Hpack.readFields, ite_eq_right (by simp)]
  split
  · next h' => rw [h] at h'; cases h'
  · next h' => rw [h] at h'; cases h'; rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.hpack.Assumptions]

namespace github_com.iasakura.wandler.hpack

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-- `readLiteral` also refuses the fields that are larger than a block may say. -/
theorem wp_Decoder_readLiteral (d : Loc) (table : Hpack.Table) (s : GoString) (mask : w64) (N : Nat)
    (hN : N ≤ 7) (hmask : uint.nat mask = 2 ^ N - 1)
    (hsize : Hpack.listSize table.entries ≤ Hpack.maxTable) :
    {{ (ownTable d table : IProp GF) }}
      (App (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"readLiteral")) (Val #s))
        (Val #mask))
    {{ (field : Wandler.Field) (rest : GoString) (ok : Bool),
        RET (PairV (PairV #field.toHpack #rest) #ok);
        ownTable d table ∗
        ⌜if ok then Hpack.readLiteral table N s = some (field, rest) ∧
            Hpack.entrySize field ≤ 2 * Hpack.maxList + 32
          else ∀ field rest, Hpack.readLiteral table N s = some (field, rest) →
            Hpack.maxList < Hpack.entrySize field⌝ }} := by
  wp_start as Hd
  wp_auto
  wp_apply wp_readInteger s mask N hN hmask as %index %rest %ok %Hindex
  cases ok with
  | false =>
    wp_auto
    rw [show (zero_val Field) = Wandler.Field.toHpack ⟨[], []⟩ from rfl]
    iapply HΦ
    iframe
    ipureintro
    rw [ite_eq_right (by decide)] at Hindex ⊢
    intro field rest h
    rw [Hpack.readLiteral] at h
    split at h
    · cases h
    · next index rest' h' =>
      have hlarge := Hindex.2 _ _ h'
      rw [ite_eq_right (by omega), lookup_large hsize hlarge] at h
      cases h
  | true =>
  simp only [↓reduceIte] at Hindex
  wp_auto
  wp_join iprop(∃ (name rest' : GoString) (ok : Bool), "Hd" ∷ ownTable d table ∗
      "name" ∷ name_ptr ↦ name ∗ "rest" ∷ rest_ptr ↦ rest' ∗ "ok" ∷ ok_ptr ↦ ok ∗
      "%Hname" ∷ ⌜(if uint.nat index = 0 then Hpack.readString rest
          else (table.lookup (uint.nat index)).map (·.name, rest)) =
        if ok then some (name, rest') else none⌝) with [Hd d index name rest ok]
      as ⟨%name, %rest', %ok, Hd, name, rest, ok, %Hname⟩
  · wp_apply wp_readString as %name %rest' %ok %Hname
    isplitr
    · ipureintro; rfl
    iexists name, rest', ok
    iframe
    ipureintro
    rw [ite_eq_left (by word), Hname]
  · wp_apply wp_Decoder_lookup $$ Hd as %entry %ok ⟨Hd, %Hentry⟩
    isplitr
    · ipureintro; rfl
    iexists entry.name, rest, ok
    iframe
    ipureintro
    rw [ite_eq_right (by word), Hentry]
    cases ok <;> rfl
  have Hliteral : Hpack.readLiteral table N s = if ok then
      (Hpack.readString rest').map fun (value, rest) => (⟨name, value⟩, rest) else none := by
    rw [Hpack.readLiteral, Hindex]
    simp only [Hname]
    cases ok <;> rfl
  cases ok with
  | false =>
    wp_auto
    rw [show (zero_val Field) = Wandler.Field.toHpack ⟨[], []⟩ from rfl]
    iapply HΦ
    iframe
    ipureintro
    rw [ite_eq_right (by decide)] at Hliteral ⊢
    rw [Hliteral]
    intro _ _ h
    cases h
  | true =>
  rw [ite_eq_left rfl] at Hliteral
  wp_auto
  wp_apply wp_readString as %value %rest'' %ok %Hvalue
  rw [Hvalue] at Hliteral
  wp_join (v := #(!decide (ok = true ∧ name.length ≤ Hpack.maxList ∧
      value.length ≤ Hpack.maxList))) at (if: _ then #true else _) with [name value]
  · have Hmax : Hpack.maxList = 65536 := rfl
    cases ok with
    | false => wp_auto; iframe; ipureintro; rfl
    | true =>
    wp_auto
    wp_apply wp_string_len as %Hname'
    by_cases Hlarge : 65536 < name.length
    · rw [decide_true_of (by word)]
      wp_auto
      iframe
      ipureintro
      rw [decide_false_of (by omega)]
      rfl
    rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_string_len as %Hvalue'
    iframe
    ipureintro
    rw [← decide_not]
    exact congrArg _ (decide_eq_decide.2 (by constructor <;> intro <;> word))
  by_cases Hok : ok = true ∧ name.length ≤ Hpack.maxList ∧ value.length ≤ Hpack.maxList
  · rw [decide_true_of Hok]
    obtain ⟨rfl, Hname', Hvalue'⟩ := Hok
    wp_auto
    rw [show Field.mk name value = Wandler.Field.toHpack ⟨name, value⟩ from rfl]
    iapply HΦ
    iframe
    ipureintro
    rw [ite_eq_left rfl]
    exact ⟨Hliteral, by rw [Hpack.entrySize]; dsimp only; omega⟩
  · rw [decide_false_of Hok]
    wp_auto
    rw [show (zero_val Field) = Wandler.Field.toHpack ⟨[], []⟩ from rfl]
    iapply HΦ
    iframe
    ipureintro
    rw [ite_eq_right (by decide), Hliteral]
    intro _ _ h
    cases ok with
    | false => cases h
    | true =>
      cases h
      rw [Hpack.entrySize]
      dsimp only
      simp only [true_and] at Hok
      omega

/-- `readField` also refuses the fields that are larger than a block may say. -/
theorem wp_Decoder_readField (d : Loc) (table : Hpack.Table) (octet : w8) (tail : GoString)
    (hfits : table.Fits) :
    {{ (ownTable d table : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"readField"))
        (Val #(octet :: tail : GoString)))
    {{ (field : Wandler.Field) (rest : GoString) (ok : Bool),
        RET (PairV (PairV #field.toHpack #rest) #ok);
        if ok then ∃ after, ownTable d after ∗ ⌜after.Fits ∧
            Hpack.readField table (octet :: tail) = some (field, after, rest) ∧
            Hpack.entrySize field ≤ 2 * Hpack.maxList + 32⌝
          else ⌜∀ field after rest, Hpack.readField table (octet :: tail) = some (field, after, rest) →
            Hpack.maxList < Hpack.entrySize field⌝ }} := by
  have hsize := Nat.le_trans hfits.1 hfits.2
  wp_start as Hd
  wp_auto
  by_cases Hindexed : 128 ≤ octet.toNat
  · have Hread : Hpack.readField table (octet :: tail) =
        match Hpack.readInteger 7 (octet :: tail) with
        | none => none
        | some (index, rest) => (table.lookup index).map (·, table, rest) := by
      rw [Hpack.readField, ite_eq_left Hindexed]
      rfl
    rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_readInteger _ (W64 127) 7 (by decide) (by decide) as %index %rest %ok %Hindex
    cases ok with
    | false =>
      wp_auto
      rw [show (zero_val Field) = Wandler.Field.toHpack ⟨[], []⟩ from rfl]
      iapply HΦ
      rw [ite_eq_right (by decide)]
      ipureintro
      rw [ite_eq_right (by decide)] at Hindex
      intro field after rest h
      rw [Hread] at h
      split at h
      · cases h
      · next index rest' h' =>
        rw [lookup_large hsize (Hindex.2 _ _ h')] at h
        cases h
    | true =>
    rw [ite_eq_left rfl] at Hindex
    rw [Hindex] at Hread
    dsimp only at Hread
    wp_auto
    wp_apply wp_Decoder_lookup $$ Hd as %field %ok ⟨Hd, %Hfield⟩
    rw [Hfield] at Hread
    iapply HΦ
    cases ok with
    | false =>
      rw [ite_eq_right (by decide)]
      ipureintro
      intro _ _ _ h
      rw [Hread] at h
      cases h
    | true =>
      rw [ite_eq_left rfl]
      iexists table
      iframe
      ipureintro
      have := entrySize_lookup hsize Hfield
      exact ⟨hfits, Hread, Nat.le_trans this (by decide)⟩
  rw [decide_false_of (by word)]
  wp_auto
  by_cases Hinsert : 64 ≤ octet.toNat
  · have Hread : Hpack.readField table (octet :: tail) =
        (Hpack.readLiteral table 6 (octet :: tail)).map
          fun (field, rest) => (field, table.insert field, rest) := by
      rw [Hpack.readField, ite_eq_right Hindexed, ite_eq_left Hinsert]
    rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_Decoder_readLiteral d table _ (W64 63) 6 (by decide) (by decide) hsize $$ Hd
      as %field %rest %ok ⟨Hd, %Hliteral⟩
    cases ok with
    | false =>
      wp_auto
      iapply HΦ
      rw [ite_eq_right (by decide)] at Hliteral ⊢
      ipureintro
      intro field' _ _ h
      rw [Hread] at h
      obtain ⟨⟨_, _⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact Hliteral _ _ h'
    | true =>
      rw [ite_eq_left rfl] at Hliteral
      wp_auto
      wp_apply wp_Decoder_insert d table field hfits.1 hfits.2
        (by have := Hliteral.2; rw [Hpack.maxList] at this; omega) $$ Hd as Hd
      iapply HΦ
      rw [ite_eq_left rfl]
      iexists table.insert field
      iframe
      ipureintro
      exact ⟨Fits.insert hfits field, by rw [Hread, Hliteral.1]; rfl, Hliteral.2⟩
  rw [decide_false_of (by word)]
  wp_auto
  by_cases Hresize : 32 ≤ octet.toNat
  · rw [decide_true_of (by word)]
    wp_auto
    rw [show (zero_val Field) = Wandler.Field.toHpack ⟨[], []⟩ from rfl]
    iapply HΦ
    rw [ite_eq_right (by decide)]
    ipureintro
    intro _ _ _ h
    rw [Hpack.readField, ite_eq_right Hindexed, ite_eq_right Hinsert, ite_eq_left Hresize] at h
    cases h
  have Hread : Hpack.readField table (octet :: tail) =
      (Hpack.readLiteral table 4 (octet :: tail)).map fun (field, rest) => (field, table, rest) := by
    rw [Hpack.readField, ite_eq_right Hindexed, ite_eq_right Hinsert, ite_eq_right Hresize]
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_Decoder_readLiteral d table _ (W64 15) 4 (by decide) (by decide) hsize $$ Hd
    as %field %rest %ok ⟨Hd, %Hliteral⟩
  iapply HΦ
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)] at Hliteral ⊢
    ipureintro
    intro field' _ _ h
    rw [Hread] at h
    obtain ⟨⟨_, _⟩, h', e⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact Hliteral _ _ h'
  | true =>
    rw [ite_eq_left rfl] at Hliteral ⊢
    iexists table
    iframe
    ipureintro
    exact ⟨hfits, by rw [Hread, Hliteral.1]; rfl, Hliteral.2⟩

/-- `readResizes` leaves the fields of the block. -/
theorem wp_Decoder_readResizes (d : Loc) (table : Hpack.Table) (block : GoString)
    (hfits : table.Fits) :
    {{ (ownTable d table : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"readResizes")) (Val #block))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        if ok then ∃ after, ownTable d after ∗ ⌜after.Fits ∧
            Hpack.decode Hpack.maxTable table block = Hpack.readFields after rest⌝
          else ⌜Hpack.decode Hpack.maxTable table block = none⌝ }} := by
  wp_start as Hd
  wp_auto
  irename block => Hblock
  ihave HI : (∃ (after : Hpack.Table) (rest : GoString), "Hblock" ∷ block_ptr ↦ rest ∗
      "Hd" ∷ ownTable d after ∗
      "%Hafter" ∷ ⌜after.Fits ∧ Hpack.decode Hpack.maxTable table block =
        Hpack.decode Hpack.maxTable after rest⌝ : IProp GF) $$ [Hblock Hd]
  · iexists table, block
    iframe
    ipureintro
    exact ⟨hfits, rfl⟩
  wp_for HI
  obtain ⟨Hfits, Hdecode⟩ := Hafter
  rw [Hdecode]
  wp_join (v := #(rest.head?.any fun octet => 32 ≤ octet.toNat ∧ octet.toNat < 64)) at
    (if: _ then _ else #false) with [Hblock]
  · cases rest with
    | nil =>
      wp_auto
      iframe; ipureintro; rfl
    | cons octet rest =>
      rw [decide_false_of (by simp)]
      wp_auto
      by_cases h : 32 ≤ octet.toNat
      · rw [decide_true_of (by word)]
        wp_auto
        iframe
        ipureintro
        exact congrArg _ (decide_eq_decide.2 (by constructor <;> intro <;> word))
      · rw [decide_false_of (by word)]
        wp_auto
        iframe
        ipureintro
        rw [List.head?_cons, Option.any_some, decide_false_of (fun h' => h h'.1)]
  cases Hresize : rest.head?.any fun octet => 32 ≤ octet.toNat ∧ octet.toNat < 64 with
  | false =>
    rw [loop_false]
    wp_auto
    iapply HΦ
    rw [ite_eq_left rfl]
    iexists after
    iframe
    ipureintro
    refine ⟨Hfits, ?_⟩
    rw [Hpack.decode, ite_eq_right (by rw [Hresize]; decide), ite_eq_left Hfits.2]
  | true =>
    have Hstep : Hpack.decode Hpack.maxTable after rest = match Hpack.readInteger 5 rest with
        | none => none
        | some (maxSize, rest) => if maxSize ≤ Hpack.maxTable then
            Hpack.decode Hpack.maxTable (after.resize maxSize) rest else none := by
      conv => lhs; rw [Hpack.decode, ite_eq_left Hresize]
      split <;> rename_i h <;> rw [h]
    rw [Hstep]
    rw [loop_true]
    wp_auto
    wp_apply wp_readInteger _ (W64 31) 5 (by decide) (by decide) as %size %rest' %ok %Hsize
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      rw [ite_eq_right (by decide)] at Hsize ⊢
      ipureintro
      split
      · rfl
      · next n rest' h =>
        have := Hsize.2 _ _ h
        rw [ite_eq_right (by rw [Hpack.maxTable]; omega)]
    | true =>
    rw [ite_eq_left rfl] at Hsize
    rw [Hsize]
    dsimp only
    wp_auto
    by_cases Hlarge : Hpack.maxTable < uint.nat size
    · rw [decide_true_of (by rw [Hpack.maxTable] at Hlarge; word)]
      wp_auto
      wp_for_post
      iapply HΦ
      rw [ite_eq_right (by decide), ite_eq_right (by omega)]
      ipureintro
      rfl
    rw [decide_false_of (by rw [Hpack.maxTable] at Hlarge; word), ite_eq_left (by omega)]
    rw [ownTable_eq d after]
    icases Hd with ⟨%entries, Hd, Hs, Hcap⟩
    wp_auto
    ihave Hd : (ownTable d ⟨after.entries, uint.nat size⟩ : IProp GF) $$ [Hd Hs Hcap]
    · rw [ownTable_eq]
      iexists entries
      rw [show W64 ((uint.nat size : Nat) : Int) = size by word]
      iframe
    wp_apply wp_Decoder_evict d ⟨after.entries, uint.nat size⟩ size
      (Nat.le_trans Hfits.1 Hfits.2) $$ Hd as Hd
    wp_for_post
    iframe
    iexists after.resize (uint.nat size), rest'
    iframe
    ipureintro
    exact ⟨⟨listSize_evict_le _ _, Nat.le_of_not_lt Hlarge⟩, rfl⟩

/-- `d` is the decoder of a connection, and `table` is its dynamic table. -/
def ownDecoder (d : Loc) (table : Hpack.Table) : IProp GF :=
  iprop(ownTable d table ∗ ⌜table.Fits⌝)

/-- `Decode` accepts a block exactly if the specification does. Then it returns what the block says,
and the decoder has the table for the next block. -/
theorem wp_Decoder_Decode (d : Loc) (before : Hpack.Table) (block : GoString) :
    {{ (ownDecoder d before : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"Decode")) (Val #block))
    {{ (sl : GoSlice) (ok : Bool), RET (PairV #sl #ok);
        if ok then ∃ fields after, sl ↦* fields.map Wandler.Field.toHpack ∗ ownDecoder d after ∗
            ⌜Hpack.Accepts before block fields after⌝
          else ⌜¬ ∃ fields after, Hpack.Accepts before block fields after⌝ }} := by
  wp_start as Hd
  unfold ownDecoder
  icases Hd with ⟨Hd, %Hfits⟩
  wp_auto
  wp_apply wp_Decoder_readResizes d before block Hfits $$ Hd as %rest %ok Hd
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hd with %Hnone
    wp_auto
    iapply HΦ
    rw [ite_eq_right (by decide)]
    ipureintro
    rintro ⟨fields, after, h, -⟩
    rw [Hpack.decode_iff.2 h] at Hnone
    cases Hnone
  | true =>
  rw [ite_eq_left rfl]
  icases Hd with ⟨%table, Hd, %Htable⟩
  obtain ⟨Htable, Hdecode⟩ := Htable
  wp_auto
  ihave HI : (∃ (table : Hpack.Table) (rest : GoString) (done : List Wandler.Field) (sl : GoSlice),
      "rest" ∷ rest_ptr ↦ rest ∗ "Hd" ∷ ownTable d table ∗ "fields" ∷ fields_ptr ↦ sl ∗
      "Hs" ∷ sl ↦* done.map Wandler.Field.toHpack ∗ "Hcap" ∷ ownSliceCap Field sl (DFrac.own 1) ∗
      "total" ∷ total_ptr ↦ W64 (Hpack.listSize done : Int) ∗
      "%Hread" ∷ ⌜table.Fits ∧ Hpack.listSize done ≤ Hpack.maxList ∧
        Hpack.decode Hpack.maxTable before block = (Hpack.readFields table rest).map
          fun (fields, after) => (done ++ fields, after)⌝ : IProp GF) $$ [rest Hd fields total]
  · iexists table, rest, [], slice.nil
    rw [List.map_nil, show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro
    exact ⟨Htable, Nat.zero_le _, by rw [Hdecode]; simp⟩
  clear Htable Hdecode
  wp_for HI
  obtain ⟨Htable, Hdone, Hdecode⟩ := Hread
  -- A field that is too large, alone or together with those before it, makes the block too large.
  have Hrefuse : ∀ fields after, Hpack.Accepts before block fields after →
      ∃ fields', fields = done ++ fields' ∧ Hpack.readFields table rest = some (fields', after) := by
    intro fields after h
    have h' := Hpack.decode_iff.2 h.1
    rw [Hdecode] at h'
    obtain ⟨⟨fields', _⟩, h', e⟩ := Option.map_eq_some_iff.1 h'
    cases e
    exact ⟨fields', rfl, h'⟩
  cases rest with
  | nil =>
    rw [decide_true_of rfl, Bool.not_true, loop_false]
    wp_auto
    iapply HΦ
    rw [ite_eq_left rfl]
    iexists done, table
    iframe
    ipureintro
    refine ⟨Htable, Hpack.decode_iff.1 ?_, Hdone⟩
    rw [Hdecode, Hpack.readFields, ite_eq_left rfl]
    simp
  | cons octet tail =>
    rw [_root_.decide_eq_false (show ¬ (octet :: tail : GoString) = [] by simp), Bool.not_false,
      loop_true]
    wp_auto
    wp_apply wp_Decoder_readField d table octet tail Htable $$ Hd as %field %rest' %ok Hd
    have Hlarge : ∀ field table' rest',
        Hpack.readField table (octet :: tail) = some (field, table', rest') →
        Hpack.maxList < Hpack.listSize done + Hpack.entrySize field →
        ¬ ∃ fields after, Hpack.Accepts before block fields after := by
      rintro field table' rest' hfield hlarge ⟨fields, after, h⟩
      obtain ⟨fields', rfl, h'⟩ := Hrefuse _ _ h
      obtain ⟨field', table'', rest'', fields', h'', rfl⟩ := readFields_cons h'
      rw [hfield] at h''
      cases h''
      have := h.2
      rw [listSize_append] at this
      have := entrySize_le_listSize (List.mem_cons_self (a := field) (l := fields'))
      omega
    cases ok with
    | false =>
      rw [ite_eq_right (by decide)]
      icases Hd with %Hfield
      wp_auto
      wp_for_post
      iapply HΦ
      rw [ite_eq_right (by decide)]
      ipureintro
      rintro ⟨fields, after, h⟩
      obtain ⟨_, _, h'⟩ := Hrefuse _ _ h
      obtain ⟨field', table'', rest'', _, h'', _⟩ := readFields_cons h'
      exact Hlarge _ _ _ h'' (by have := Hfield _ _ _ h''; omega) ⟨fields, after, h⟩
    | true =>
    rw [ite_eq_left rfl]
    icases Hd with ⟨%table', Hd, %Hfield⟩
    obtain ⟨Htable', Hfield, Hsize⟩ := Hfield
    wp_auto
    wp_apply wp_entrySize as -
    rw [Hpack.maxList] at Hdone Hsize
    rw [word_add]
    by_cases Htotal : Hpack.maxList < Hpack.listSize done + Hpack.entrySize field
    · rw [decide_true_of (by rw [Hpack.maxList] at Htotal; word)]
      wp_auto
      wp_for_post
      iapply HΦ
      rw [ite_eq_right (by decide)]
      ipureintro
      exact Hlarge _ _ _ Hfield Htotal
    rw [decide_false_of (by rw [Hpack.maxList] at Htotal; word)]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl₁ ⟨Hs₁, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
    wp_for_post
    iframe
    iexists table', rest', done ++ [field], sl'
    rw [List.map_append, listSize_append, listSize_singleton]
    iframe
    ipureintro
    refine ⟨Htable', Nat.le_of_not_lt Htotal, ?_⟩
    rw [Hdecode, readFields_step Hfield, Option.map_map]
    congr 1; funext x; simp

end github_com.iasakura.wandler.hpack

end proof

end Perennial
