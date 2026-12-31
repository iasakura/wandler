/-
A decoder for the Huffman code of HPACK (RFC 7541, 5.2 and appendix B), as a function. It computes
the relation `IsHuffman` (`readHuffman_iff`).
-/
module

public import Wandler.Http.Hpack.Spec

@[expose] public section

namespace Wandler.Hpack

/-! ## The decoder -/

/-- The Huffman code as a binary tree. The bits of a code are the way from the root to its leaf. -/
inductive Tree where
  | empty
  | leaf (symbol : Nat)
  | node (zero one : Tree)
deriving DecidableEq, Repr

namespace Tree

def child : Tree → Bool → Tree
  | node zero one, bit => if bit then one else zero
  | _, _ => empty

/-- The tree at the end of a way. -/
def descend (tree : Tree) (way : List Bool) : Tree := way.foldl child tree

def insert (symbol : Nat) : List Bool → Tree → Tree
  | [], _ => leaf symbol
  | bit :: way, tree =>
    if bit then node (tree.child false) (insert symbol way (tree.child true))
    else node (insert symbol way (tree.child false)) (tree.child true)

/-- The leaves, with the ways to them. -/
def leaves : Tree → List (List Bool × Nat)
  | empty => []
  | leaf symbol => [([], symbol)]
  | node zero one =>
    zero.leaves.map (fun (way, symbol) => (false :: way, symbol)) ++
      one.leaves.map (fun (way, symbol) => (true :: way, symbol))

end Tree

/-- The tree of appendix B. The symbol 256 is EOS. -/
@[irreducible] def huffmanTree : Tree :=
  codes.zipIdx.foldl (fun tree (code, symbol) => tree.insert symbol code) .empty

/-- The string that the codes stand for. `tree` is where the bits since the last whole code lead to,
`count` is their number, and `ones` says whether all of them are 1. -/
def readCodes (tree : Tree) (count : Nat) (ones : Bool) : List Bool → Option Bytes
  | [] => if count ≤ 7 ∧ ones then some [] else none
  | bit :: rest =>
    match tree.child bit with
    | .leaf symbol =>
      if symbol = 256 then none
      else (readCodes huffmanTree 0 true rest).map (BitVec.ofNat 8 symbol :: ·)
    | .node zero one => readCodes (.node zero one) (count + 1) (ones && bit) rest
    | .empty => none

def readHuffman (encoded : Bytes) : Option Bytes := readCodes huffmanTree 0 true (bits encoded)

/-! ## The tree has the codes of appendix B -/

theorem descend_empty (way : List Bool) : Tree.empty.descend way = .empty := by
  induction way with
  | nil => rfl
  | cons bit way ih => exact ih

theorem mem_leaves {tree : Tree} {way : List Bool} {symbol : Nat} :
    (way, symbol) ∈ tree.leaves ↔ tree.descend way = .leaf symbol := by
  induction tree generalizing way with
  | empty => simp [Tree.leaves, descend_empty]
  | leaf symbol' =>
    cases way with
    | nil => simp [Tree.leaves, Tree.descend, eq_comm]
    | cons bit way =>
      have : (Tree.leaf symbol').descend (bit :: way) = .empty := descend_empty way
      simp [Tree.leaves, this]
  | node zero one ih₀ ih₁ =>
    cases way with
    | nil => simp [Tree.leaves, Tree.descend]
    | cons bit way =>
      have : (Tree.node zero one).descend (bit :: way) = (if bit then one else zero).descend way :=
        rfl
      cases bit <;> simp [Tree.leaves, this, ih₀, ih₁]

/-- No code ends inside the tree: each leaf is at the end of its code. -/
theorem leaves_codes : ∀ leaf ∈ huffmanTree.leaves, codes[leaf.2]? = some leaf.1 := by
  have : huffmanTree.leaves.all (fun leaf => codes[leaf.2]? = some leaf.1) = true := by
    decide +kernel
  simpa using this

/-- Each code leads to its leaf. So no code begins another one. -/
theorem descend_codes :
    ∀ symbol < 257, huffmanTree.descend (codes.getD symbol []) = .leaf symbol := by
  have : (List.range 257).all
      (fun symbol => huffmanTree.descend (codes.getD symbol []) = .leaf symbol) = true := by
    decide +kernel
  simpa using this

theorem codes_length : codes.length = 257 := by decide +kernel

theorem eosCode_eq : eosCode = List.replicate 30 true := by decide +kernel

theorem readCodes_ones : ∀ count ≤ 7,
    readCodes huffmanTree 0 true (List.replicate count true) = some [] := by
  have : (List.range 8).all
      (fun count => readCodes huffmanTree 0 true (List.replicate count true) = some []) = true := by
    decide +kernel
  simpa [Nat.lt_succ_iff] using this

/-! ## The decoder computes the relation -/

theorem isPadding_iff {padding : List Bool} (h : padding.length ≤ 7) :
    padding <+: eosCode ↔ padding.all id := by
  rw [eosCode_eq, List.prefix_replicate_iff]
  constructor
  · rintro ⟨-, h⟩; rw [h]; simp
  · intro h
    exact ⟨by omega, List.eq_replicate_iff.2 ⟨rfl, by simpa using h⟩⟩

theorem codeOf_symbol {symbol : Nat} {code : List Bool} (h : codes[symbol]? = some code)
    (hne : symbol ≠ 256) : codeOf (BitVec.ofNat 8 symbol) = code := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [codes_length] at hlt
  have : (BitVec.ofNat 8 symbol).toNat = symbol := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [codeOf, this, List.getD_eq_getElem?_getD, h]; rfl

theorem readCodes_sound {way rest : List Bool} {string : Bytes}
    (h : readCodes (huffmanTree.descend way) way.length (way.all id) rest = some string) :
    ∃ padding : List Bool, way ++ rest = string.flatMap codeOf ++ padding ∧
      padding.length ≤ 7 ∧ padding <+: eosCode := by
  induction rest generalizing way string with
  | nil =>
    rw [readCodes] at h
    split at h
    · next hpadding =>
      cases h
      exact ⟨way, by simp, hpadding.1, (isPadding_iff hpadding.1).2 hpadding.2⟩
    · cases h
  | cons bit rest ih =>
    have step : (huffmanTree.descend way).child bit = huffmanTree.descend (way ++ [bit]) := by
      simp [Tree.descend]
    rw [readCodes, step] at h
    split at h
    · next symbol hleaf =>
      split at h
      · cases h
      · next hne =>
        obtain ⟨string', h', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨padding, hrest, hpadding⟩ := ih (way := []) h'
        refine ⟨padding, ?_, hpadding⟩
        rw [List.nil_append] at hrest
        rw [List.flatMap_cons, codeOf_symbol (leaves_codes _ (mem_leaves.2 hleaf)) hne, hrest]
        simp
    · next zero one hnode =>
      rw [← hnode, show way.length + 1 = (way ++ [bit]).length by simp,
        show (way.all id && bit) = (way ++ [bit]).all id by simp] at h
      obtain ⟨padding, hrest, hpadding⟩ := ih h
      exact ⟨padding, by rw [← hrest]; simp, hpadding⟩
    · cases h

theorem readCodes_code {tree : Tree} {code : List Bool} {symbol : Nat} (hne : code ≠ [])
    (hcode : tree.descend code = .leaf symbol) (hsymbol : symbol ≠ 256) (count : Nat) (ones : Bool)
    (rest : List Bool) :
    readCodes tree count ones (code ++ rest) =
      (readCodes huffmanTree 0 true rest).map (BitVec.ofNat 8 symbol :: ·) := by
  induction code generalizing tree count ones with
  | nil => exact absurd rfl hne
  | cons bit code ih =>
    have hcode : (tree.child bit).descend code = .leaf symbol := hcode
    rw [List.cons_append, readCodes]
    cases code with
    | nil =>
      rw [show tree.child bit = .leaf symbol from hcode]
      simp only [ite_eq_right hsymbol, List.nil_append]
    | cons bit' code =>
      cases h : tree.child bit with
      | node zero one => exact ih (by simp) (by rw [← h]; exact hcode) _ _
      | leaf _ | empty =>
        rw [h] at hcode
        exact absurd ((descend_empty code).symm.trans hcode) (by simp)

theorem readCodes_complete {string : Bytes} {padding : List Bool} (hlength : padding.length ≤ 7)
    (hpadding : padding <+: eosCode) :
    readCodes huffmanTree 0 true (string.flatMap codeOf ++ padding) = some string := by
  induction string with
  | nil =>
    have := (List.prefix_replicate_iff.1 (eosCode_eq ▸ hpadding)).2
    rw [this]
    exact readCodes_ones _ hlength
  | cons octet string ih =>
    have hlt := octet.isLt
    have hcode : huffmanTree.descend (codeOf octet) = .leaf octet.toNat :=
      descend_codes _ (by omega)
    have hne : codeOf octet ≠ [] := by
      intro h
      rw [h] at hcode
      have : huffmanTree.descend [] ≠ .leaf octet.toNat := by
        have hroot : (huffmanTree.child true ≠ .empty) := by decide +kernel
        intro h
        exact hroot (by rw [show huffmanTree = _ from h]; rfl)
      exact this hcode
    rw [List.flatMap_cons, List.append_assoc, readCodes_code hne hcode (by omega), ih]
    simp

theorem readHuffman_iff {encoded string : Bytes} :
    readHuffman encoded = some string ↔ IsHuffman encoded string := by
  constructor
  · exact fun h => readCodes_sound (way := []) h
  · rintro ⟨padding, hbits, hlength, hpadding⟩
    rw [readHuffman, hbits, readCodes_complete hlength hpadding]

end Wandler.Hpack
