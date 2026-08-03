import Erdos128.C4Certificate.MomentsCore

set_option linter.style.header false

/-!
# Per-order memory-bounded evaluator for the C4 moment tables

`MomentTables` is convenient for the semantic proof because its outer array
can be addressed uniformly by a block slot.  Kernel reduction is much more
memory-efficient when those ten arrays are named record fields.  This module
implements that evaluator and proves, symbolically, that forgetting the field
names gives exactly the semantic evaluator from `MomentsCore` for an arbitrary
list of orders.  It deliberately leaves the complete 720-order aggregate to
the compatibility module `FastMoments`.
-/

namespace Erdos128.C4Certificate

structure FastMomentTables where
  s0 : Array Nat
  s20 : Array Nat
  s21 : Array Nat
  u40 : Array Nat
  u41 : Array Nat
  u43 : Array Nat
  u47 : Array Nat
  u412 : Array Nat
  u413 : Array Nat
  u430 : Array Nat
  deriving DecidableEq, Repr

def emptyFastMomentTables : FastMomentTables where
  s0 := Array.replicate (3 * 3) 0
  s20 := Array.replicate (15 * 15) 0
  s21 := Array.replicate (10 * 10) 0
  u40 := Array.replicate (16 * 16) 0
  u41 := Array.replicate (12 * 12) 0
  u43 := Array.replicate (10 * 10) 0
  u47 := Array.replicate (9 * 9) 0
  u412 := Array.replicate (9 * 9) 0
  u413 := Array.replicate (8 * 8) 0
  u430 := Array.replicate (7 * 7) 0

/-- Forget the named-field representation. -/
def FastMomentTables.toMomentTables (s : FastMomentTables) : MomentTables :=
  #[s.s0, s.s20, s.s21, s.u40, s.u41, s.u43, s.u47, s.u412, s.u413, s.u430]

def bumpFastTable (s : FastMomentTables) (block : Block) (i j : Nat) :
    FastMomentTables :=
  match block with
  | .s0 => { s with s0 := bumpArray (i * 3 + j) s.s0 }
  | .s2 false => { s with s20 := bumpArray (i * 15 + j) s.s20 }
  | .s2 true => { s with s21 := bumpArray (i * 10 + j) s.s21 }
  | .u4 root =>
      if root = 0 then { s with u40 := bumpArray (i * 16 + j) s.u40 }
      else if root = 1 then { s with u41 := bumpArray (i * 12 + j) s.u41 }
      else if root = 3 then { s with u43 := bumpArray (i * 10 + j) s.u43 }
      else if root = 7 then { s with u47 := bumpArray (i * 9 + j) s.u47 }
      else if root = 12 then { s with u412 := bumpArray (i * 9 + j) s.u412 }
      else if root = 13 then { s with u413 := bumpArray (i * 8 + j) s.u413 }
      else if root = 30 then { s with u430 := bumpArray (i * 7 + j) s.u430 }
      else s

def bumpFastPair (s : FastMomentTables) (block : Block) :
    Option (Nat × Nat) → FastMomentTables
  | some (i, j) => bumpFastTable s block i j
  | none => s

def addFastOrderMoments (m : Mask) (s : FastMomentTables)
    (p : Fin 6 → Fin 6) : FastMomentTables :=
  let s := bumpFastPair s .s0 (featureIndexPair .s0 m p)
  let rootEdge := maskAdj m (p 0) (p 1)
  let s := bumpFastPair s (.s2 rootEdge) (featureIndexPair (.s2 rootEdge) m p)
  let roots := rootsOfPerm p
  let code := canonicalRootCode m roots
  let root := code / 256
  let pair :=
    match keyIndex (leafProfileAtCode m roots (p 4) code) (blockKeys (.u4 root)),
        keyIndex (leafProfileAtCode m roots (p 5) code) (blockKeys (.u4 root)) with
    | some i, some j => some (i, j)
    | _, _ => none
  bumpFastPair s (.u4 root) pair

@[simp]
theorem toMomentTables_emptyFastMomentTables :
    emptyFastMomentTables.toMomentTables = emptyMomentTables := by
  rfl

theorem toMomentTables_bumpFastTable (s : FastMomentTables)
    (block : Block) (i j : Nat) :
    (bumpFastTable s block i j).toMomentTables =
      bumpTable s.toMomentTables block i j := by
  cases block with
  | s0 => rfl
  | s2 rootEdge => cases rootEdge <;> rfl
  | u4 root =>
      by_cases h0 : root = 0
      · subst root; rfl
      by_cases h1 : root = 1
      · subst root; rfl
      by_cases h3 : root = 3
      · subst root; rfl
      by_cases h7 : root = 7
      · subst root; rfl
      by_cases h12 : root = 12
      · subst root; rfl
      by_cases h13 : root = 13
      · subst root; rfl
      by_cases h30 : root = 30
      · subst root; rfl
      by_cases hle : root ≤ 30
      · interval_cases root <;>
          simp_all [bumpFastTable, FastMomentTables.toMomentTables, bumpTable,
            blockSlot]
      · have hlarge : 31 ≤ root := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlarge
        simp only [bumpFastTable, h0, h1, h3, h7, h12, h13, h30]
        have hslot : blockSlot (.u4 (31 + k)) = none := by
          rw [Nat.add_comm]
          rfl
        unfold bumpTable
        rw [hslot]
        simp only [if_false]

theorem toMomentTables_bumpFastPair (s : FastMomentTables) (block : Block)
    (pair : Option (Nat × Nat)) :
    (bumpFastPair s block pair).toMomentTables =
      bumpPair s.toMomentTables block pair := by
  cases pair with
  | none => rfl
  | some pair =>
      rcases pair with ⟨i, j⟩
      exact toMomentTables_bumpFastTable s block i j

theorem toMomentTables_addFastOrderMoments (m : Mask) (s : FastMomentTables)
    (p : Fin 6 → Fin 6) :
    (addFastOrderMoments m s p).toMomentTables =
      addOrderMoments m s.toMomentTables p := by
  simp only [addFastOrderMoments, addOrderMoments]
  repeat' rw [toMomentTables_bumpFastPair]
  rfl

theorem toMomentTables_foldl_addFastOrderMoments (m : Mask)
    (orders : List (Fin 6 → Fin 6)) (s : FastMomentTables) :
    (orders.foldl (addFastOrderMoments m) s).toMomentTables =
      orders.foldl (addOrderMoments m) s.toMomentTables := by
  induction orders generalizing s with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.foldl_cons]
      rw [ih]
      rw [toMomentTables_addFastOrderMoments]

end Erdos128.C4Certificate
