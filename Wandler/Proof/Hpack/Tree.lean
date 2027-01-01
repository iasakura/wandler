/-
The Huffman code in a string, as the Go code has it (`huffmanTree` in `hpack/tables.go`), and what
one step along it does.
-/
module

public import Wandler.Http.Hpack.Huffman
public import Wandler.Proof.Chars
public import Wandler.Code.github_com.iasakura.wandler.hpack

@[expose] public section

namespace Wandler.Hpack

/-- A string as a number, which Lean's kernel can index quickly. -/
def pack (bytes : Bytes) : Nat := bytes.foldr (fun octet rest => octet.toNat + 256 * rest) 0

def octetAt (packed i : Nat) : Nat := packed / 256 ^ i % 256

theorem octetAt_pack {bytes : Bytes} {i : Nat} (h : i < bytes.length) :
    ∃ octet : Byte, bytes[i]? = some octet ∧ octet.toNat = octetAt (pack bytes) i := by
  induction bytes generalizing i with
  | nil => cases h
  | cons octet bytes ih =>
    have hoctet := octet.isLt
    have hpack : pack (octet :: bytes) = octet.toNat + 256 * pack bytes := rfl
    cases i with
    | zero => exact ⟨octet, rfl, by rw [octetAt, hpack]; omega⟩
    | succ i =>
      obtain ⟨octet', h₁, h₂⟩ := ih (Nat.lt_of_succ_lt_succ h)
      refine ⟨octet', h₁, h₂.trans ?_⟩
      rw [octetAt, octetAt, hpack, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        show (octet.toNat + 256 * pack bytes) / 256 = pack bytes by omega]

/-- `packed` describes `tree` with the two octets at `i`: what it is, and which one. The children of
node `n` are described at `4 * n` and `4 * n + 2`. -/
def Tree.isAt (packed : Nat) : Tree → Nat → Bool
  | .empty, _ => false
  | .leaf symbol, i =>
    if symbol = 256 then octetAt packed i = 2
    else octetAt packed i = 1 && octetAt packed (i + 1) = symbol
  | .node zero one, i =>
    octetAt packed i = 0 && zero.isAt packed (4 * octetAt packed (i + 1)) &&
      one.isAt packed (4 * octetAt packed (i + 1) + 2)

/-- `tree` is node `n` of `packed`. -/
def Tree.isNode (packed : Nat) (n : Nat) : Tree → Bool
  | .node zero one => n < 256 && zero.isAt packed (4 * n) && one.isAt packed (4 * n + 2)
  | _ => false

def Tree.height : Tree → Nat
  | .node zero one => max zero.height one.height + 1
  | _ => 0

theorem huffmanTree_height : huffmanTree.height = 30 := by decide +kernel

open Perennial in
/-- The string of the Go code is the tree of appendix B. -/
theorem goHuffmanTree_eq [GooseExts] [GoGlobalContext] : ∃ bytes : GoString,
    github_com.iasakura.wandler.hpack.huffmanTree = #bytes ∧ bytes.length = 1024 ∧
      huffmanTree.isNode (pack bytes) 0 = true :=
  ⟨_, rfl, by decide +kernel, by decide +kernel⟩

/-- Where a child of node `n` is described. -/
abbrev childAt (n : Nat) (bit : Bool) : Nat := 4 * n + if bit then 2 else 0

theorem Tree.isNode_lt {packed n : Nat} {tree : Tree} (h : tree.isNode packed n) : n < 256 := by
  cases tree <;> simp_all [Tree.isNode]

/-- What the next bit does at node `n`: it leads to another node, or to the end of the code of an
octet, or to EOS. -/
theorem Tree.isNode_step {bytes : Bytes} (hbytes : bytes.length = 1024) {n : Nat} {tree : Tree}
    (h : tree.isNode (pack bytes) n) (bit : Bool) : ∃ kind value : Byte,
      bytes[childAt n bit]? = some kind ∧ bytes[childAt n bit + 1]? = some value ∧
      (kind = 0 ∧ (tree.child bit).isNode (pack bytes) value.toNat ∧
          (tree.child bit).height + 1 ≤ tree.height ∧
          (∀ count ones rest, readCodes tree count ones (bit :: rest) =
            readCodes (tree.child bit) (count + 1) (ones && bit) rest) ∨
        kind = 1 ∧ (∀ count ones rest, readCodes tree count ones (bit :: rest) =
            (readCodes huffmanTree 0 true rest).map (value :: ·)) ∨
        kind = 2 ∧ (∀ count ones rest, readCodes tree count ones (bit :: rest) = none)) := by
  have hn := Tree.isNode_lt h
  obtain ⟨zero, one, rfl⟩ : ∃ zero one, tree = .node zero one := by
    cases tree <;> simp_all [Tree.isNode]
  have hchild : ((Tree.node zero one).child bit).isAt (pack bytes) (childAt n bit) = true := by
    simp only [Tree.isNode, Bool.and_eq_true] at h
    cases bit
    · exact h.1.2
    · exact h.2
  have hheight : ((Tree.node zero one).child bit).height + 1 ≤ (Tree.node zero one).height := by
    cases bit <;> simp only [Tree.child, Tree.height, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hread : ∀ count ones rest, readCodes (.node zero one) count ones (bit :: rest) =
      match (Tree.node zero one).child bit with
      | .leaf symbol =>
        if symbol = 256 then none
        else (readCodes huffmanTree 0 true rest).map (BitVec.ofNat 8 symbol :: ·)
      | .node zero one => readCodes (.node zero one) (count + 1) (ones && bit) rest
      | .empty => none := fun _ _ _ => by rw [readCodes]; rfl
  have hi : childAt n bit + 1 < bytes.length := by
    rw [childAt]; split <;> omega
  obtain ⟨kind, h₀, hkind⟩ := octetAt_pack (Nat.lt_of_succ_lt hi)
  obtain ⟨value, h₁, hvalue⟩ := octetAt_pack hi
  refine ⟨kind, value, h₀, h₁, ?_⟩
  generalize (Tree.node zero one).child bit = child at *
  cases child with
  | empty => simp [Tree.isAt] at hchild
  | leaf symbol =>
    rw [Tree.isAt] at hchild
    split at hchild
    · refine .inr (.inr ⟨BitVec.eq_of_toNat_eq (hkind.trans (by simpa using hchild)), ?_⟩)
      simp_all
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchild
      refine .inr (.inl ⟨BitVec.eq_of_toNat_eq (hkind.trans hchild.1), ?_⟩)
      have hsymbol : BitVec.ofNat 8 symbol = value := by
        rw [← hchild.2, ← hvalue, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      simp_all
  | node zero' one' =>
    simp only [Tree.isAt, Bool.and_eq_true, decide_eq_true_eq] at hchild
    refine .inl ⟨BitVec.eq_of_toNat_eq (hkind.trans hchild.1.1), ?_, hheight, hread⟩
    simp only [Tree.isNode, Bool.and_eq_true, decide_eq_true_eq, hvalue]
    exact ⟨⟨hvalue ▸ value.isLt, hchild.1.2⟩, hchild.2⟩

/-! ## The bits of an octet -/

/-- The bits of an octet from bit `j` on, with bit 0 as the most significant one. -/
def bitsFrom (octet : Byte) (j : Nat) : List Bool := ((List.range 8).map octet.getMsbD).drop j

theorem bits_cons (octet : Byte) (octets : Bytes) :
    bits (octet :: octets) = bitsFrom octet 0 ++ bits octets := rfl

theorem bitsFrom_eight (octet : Byte) : bitsFrom octet 8 = [] := rfl

/-- The next bit, as the Go code finds it: `octet <<< j` is what is left of the octet. -/
theorem bitsFrom_lt {octet : Byte} {j : Nat} (h : j < 8) :
    bitsFrom octet j = decide (128 ≤ (octet <<< j).toNat) :: bitsFrom octet (j + 1) := by
  have hbit : octet.getMsbD j = decide (128 ≤ (octet <<< j).toNat) := by
    rw [← BitVec.msb_eq_decide (octet <<< j), BitVec.msb, BitVec.getMsbD_shiftLeft]; simp
  rw [bitsFrom, List.drop_eq_getElem_cons (by simpa using h), ← hbit]
  simp [bitsFrom]

theorem shiftLeft_succ (octet : Byte) (j : Nat) : octet <<< j * 2 = octet <<< (j + 1) := by
  rw [BitVec.shiftLeft_add, show (2 : Byte) = BitVec.twoPow 8 1 from rfl,
    BitVec.mul_twoPow_eq_shiftLeft]

/-! ## The state of the Go decoder -/

/-- What `readHuffman` knows while it reads `encoded`: it has decoded `done`, is at node `n` after
`count` bits, and the bits `todo` are left. -/
structure HuffmanRead (packed : Nat) (encoded done : Bytes) (n count : Nat) (ones : Bool)
    (todo : List Bool) (tree : Tree) : Prop where
  node : tree.isNode packed n
  small : count + tree.height ≤ 30
  read : readHuffman encoded = (readCodes tree count ones todo).map (done ++ ·)

theorem HuffmanRead.start {packed : Nat} (h : huffmanTree.isNode packed 0) (encoded : Bytes) :
    HuffmanRead packed encoded [] 0 0 true (bits encoded) huffmanTree where
  node := h
  small := by simp [huffmanTree_height]
  read := by simp [readHuffman]

theorem HuffmanRead.finish {packed n count : Nat} {encoded done : Bytes} {ones : Bool} {tree : Tree}
    (h : HuffmanRead packed encoded done n count ones [] tree) :
    readHuffman encoded = if (decide (count ≤ 7) && ones) = true then some done else none := by
  rw [h.read, readCodes]
  by_cases hcount : count ≤ 7 <;> cases ones <;> simp [hcount]

theorem HuffmanRead.step {bytes : Bytes} (hbytes : bytes.length = 1024) {n count : Nat}
    (hroot : huffmanTree.isNode (pack bytes) 0) {encoded done : Bytes} {ones bit : Bool}
    {todo : List Bool} {tree : Tree}
    (h : HuffmanRead (pack bytes) encoded done n count ones (bit :: todo) tree) :
    ∃ kind value : Byte,
      bytes[childAt n bit]? = some kind ∧ bytes[childAt n bit + 1]? = some value ∧
      (kind = 0 ∧ HuffmanRead (pack bytes) encoded done value.toNat (count + 1) (ones && bit) todo
          (tree.child bit) ∨
        kind = 1 ∧ HuffmanRead (pack bytes) encoded (done ++ [value]) 0 0 true todo huffmanTree ∨
        kind = 2 ∧ readHuffman encoded = none) := by
  obtain ⟨kind, value, h₀, h₁, hstep⟩ := Tree.isNode_step hbytes h.node bit
  refine ⟨kind, value, h₀, h₁, ?_⟩
  have hsmall := h.small
  rcases hstep with ⟨hkind, hnode, hheight, hread⟩ | ⟨hkind, hread⟩ | ⟨hkind, hread⟩
  · exact .inl ⟨hkind, hnode, by omega, by rw [h.read, hread]⟩
  · refine .inr (.inl ⟨hkind, hroot, by simp [huffmanTree_height], ?_⟩)
    rw [h.read, hread, Option.map_map]
    congr 1; funext x; simp
  · exact .inr (.inr ⟨hkind, by rw [h.read, hread]; rfl⟩)

end Wandler.Hpack
