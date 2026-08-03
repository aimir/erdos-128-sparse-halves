import Erdos128.C4Certificate.Defs

set_option linter.style.header false

/-!
# Per-order finite moment-table machinery

The certificate uses only ten flag blocks.  This light module defines their
integer moment matrices, the contribution of one vertex order, and the
semantic proof for folding over an arbitrary list of orders.  It deliberately
does not import the literal list of all 720 orders; the complete aggregate
lives in `Moments`.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

/-- Slot occupied by each of the ten blocks occurring in the certificate. -/
def blockSlot : Block → Option Nat
  | .s0 => some 0
  | .s2 false => some 1
  | .s2 true => some 2
  | .u4 0 => some 3
  | .u4 1 => some 4
  | .u4 3 => some 5
  | .u4 7 => some 6
  | .u4 12 => some 7
  | .u4 13 => some 8
  | .u4 30 => some 9
  | _ => none

/-- A table is an array of the ten flattened square moment matrices. -/
abbrev MomentTables := Array (Array Nat)

def emptyMomentTables : MomentTables := #[
  Array.replicate (3 * 3) 0,
  Array.replicate (15 * 15) 0,
  Array.replicate (10 * 10) 0,
  Array.replicate (16 * 16) 0,
  Array.replicate (12 * 12) 0,
  Array.replicate (10 * 10) 0,
  Array.replicate (9 * 9) 0,
  Array.replicate (9 * 9) 0,
  Array.replicate (8 * 8) 0,
  Array.replicate (7 * 7) 0]

def tableArray (s : MomentTables) (block : Block) : Array Nat :=
  match blockSlot block with
  | some k => s[k]?.getD #[]
  | none => #[]

def tableEntry (s : MomentTables) (block : Block) (i j : Nat) : Nat :=
  (tableArray s block)[i * (blockKeys block).length + j]?.getD 0

def bumpArray (k : Nat) (a : Array Nat) : Array Nat :=
  if h : k < a.size then a.set k (a[k] + 1) else a

def bumpTable (s : MomentTables) (block : Block) (i j : Nat) : MomentTables :=
  match hslot : blockSlot block with
  | some k =>
      if hk : k < s.size then
        s.set k (bumpArray (i * (blockKeys block).length + j) s[k])
      else s
  | none => s

def bumpPair (s : MomentTables) (block : Block) :
    Option (Nat × Nat) → MomentTables
  | some (i, j) => bumpTable s block i j
  | none => s

/-- Add the three active flag-block entries contributed by one vertex order. -/
def addOrderMoments (m : Mask) (s : MomentTables) (p : Fin 6 → Fin 6) :
    MomentTables :=
  let s := bumpPair s .s0 (featureIndexPair .s0 m p)
  let rootEdge := maskAdj m (p 0) (p 1)
  let s := bumpPair s (.s2 rootEdge) (featureIndexPair (.s2 rootEdge) m p)
  let roots := rootsOfPerm p
  let code := canonicalRootCode m roots
  let root := code / 256
  let pair :=
    match keyIndex (leafProfileAtCode m roots (p 4) code) (blockKeys (.u4 root)),
        keyIndex (leafProfileAtCode m roots (p 5) code) (blockKeys (.u4 root)) with
    | some i, some j => some (i, j)
    | _, _ => none
  bumpPair s (.u4 root) pair

structure MomentEntry where
  i : Nat
  j : Nat
  count : Nat
  deriving Repr

/-- Expand a sparse list of nonzero entries to a flattened dense matrix. -/
def denseArray (d : Nat) (entries : List MomentEntry) : Array Nat :=
  (List.range (d * d)).map (fun k ↦
    (entries.filter (fun e ↦ e.i * d + e.j = k)).map MomentEntry.count |>.sum) |>.toArray

/-- Assemble the ten sparse matrices in slot order. -/
def mkMomentTables
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry) :
    MomentTables := #[
  denseArray 3 s0,
  denseArray 15 s20,
  denseArray 10 s21,
  denseArray 16 u40,
  denseArray 12 u41,
  denseArray 10 u43,
  denseArray 9 u47,
  denseArray 9 u412,
  denseArray 8 u413,
  denseArray 7 u430]

/-- Flattened matrix sizes in slot order. -/
def tableSizes : Array Nat := #[
  3 * 3, 15 * 15, 10 * 10, 16 * 16, 12 * 12,
  10 * 10, 9 * 9, 9 * 9, 8 * 8, 7 * 7]

/-- A table has the ten fixed dimensions prescribed by `blockKeys`. -/
def TablesSized (s : MomentTables) : Prop :=
  s.size = 10 ∧ ∀ k < 10,
    (s[k]?.getD #[]).size = tableSizes[k]?.getD 0

theorem emptyMomentTables_sized : TablesSized emptyMomentTables := by
  constructor
  · norm_num [emptyMomentTables]
  · intro k hk
    interval_cases k <;> norm_num [emptyMomentTables, tableSizes]

def optValue (v : List ℚ) : Option Nat → ℚ
  | some i => v.getD i 0
  | none => 0

def pairCount {P : Type} (l : List P) (f g : P → Option Nat) (i j : Nat) : Nat :=
  (l.filter fun p ↦ f p = some i ∧ g p = some j).length

lemma pairCount_cons {P : Type} (p : P) (l : List P)
    (f g : P → Option Nat) (i j : Nat) :
    pairCount (p :: l) f g i j =
      if f p = some i ∧ g p = some j then pairCount l f g i j + 1
      else pairCount l f g i j := by
  by_cases h : f p = some i ∧ g p = some j
  · simp [pairCount, h, Nat.add_comm]
  · simp [pairCount, h]

lemma keyIndex_lt {key i : Nat} {keys : List Nat}
    (h : keyIndex key keys = some i) : i < keys.length := by
  induction keys generalizing i with
  | nil => simp [keyIndex] at h
  | cons k ks ih =>
      simp only [keyIndex] at h
      split at h
      · injection h with hi
        subst i
        simp
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨j, hj, hji⟩ := h
        subst i
        simp only [List.length_cons, Nat.succ_lt_succ_iff]
        exact ih hj

lemma featureIndex_lt {block : Block} {m : Mask} {p : Fin 6 → Fin 6}
    {right : Bool} {i : Nat} (h : featureIndex block m p right = some i) :
    i < (blockKeys block).length := by
  cases block with
  | s0 =>
      simp only [featureIndex] at h
      exact keyIndex_lt h
  | s2 rootEdge =>
      simp only [featureIndex] at h
      split at h
      · exact keyIndex_lt h
      · contradiction
  | u4 root =>
      simp only [featureIndex] at h
      split at h
      · exact keyIndex_lt h
      · contradiction

theorem sum_optValue_mul_eq_pairCounts {P : Type} (l : List P)
    (f g : P → Option Nat) (v : List ℚ) (d : Nat)
    (hf : ∀ p i, f p = some i → i < d)
    (hg : ∀ p i, g p = some i → i < d) :
    (l.map fun p ↦ optValue v (f p) * optValue v (g p)).sum =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        (pairCount l f g i j : ℚ) * v.getD i 0 * v.getD j 0 := by
  induction l with
  | nil => simp [pairCount]
  | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, ih]
      cases hfp : f p with
      | none => simp [pairCount, optValue, hfp]
      | some i =>
          cases hgp : g p with
          | none => simp [pairCount, optValue, hfp, hgp]
          | some j =>
              have hi : i ∈ Finset.range d := Finset.mem_range.mpr (hf p i hfp)
              have hj : j ∈ Finset.range d := Finset.mem_range.mpr (hg p j hgp)
              simp_rw [pairCount_cons]
              simp [optValue, hfp, hgp, add_mul]
              have hsplit :
                  (∑ x ∈ Finset.range d, ∑ y ∈ Finset.range d,
                    if i = x ∧ j = y then
                      (pairCount ps f g x y : ℚ) * v.getD x 0 * v.getD y 0 +
                        v.getD x 0 * v.getD y 0
                    else (pairCount ps f g x y : ℚ) * v.getD x 0 * v.getD y 0) =
                    (∑ x ∈ Finset.range d, ∑ y ∈ Finset.range d,
                      (pairCount ps f g x y : ℚ) * v.getD x 0 * v.getD y 0) +
                    (∑ x ∈ Finset.range d, ∑ y ∈ Finset.range d,
                      if i = x ∧ j = y then v.getD x 0 * v.getD y 0 else 0) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro x hx
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro y hy
                by_cases hxy : i = x ∧ j = y <;> simp [hxy]
              have hdelta :
                  (∑ x ∈ Finset.range d, ∑ y ∈ Finset.range d,
                    if i = x ∧ j = y then v.getD x 0 * v.getD y 0 else 0) =
                    v.getD i 0 * v.getD j 0 := by
                rw [Finset.sum_eq_single_of_mem i hi]
                · simp only [true_and]
                  rw [Finset.sum_eq_single_of_mem j hj]
                  · simp
                  · intro y hy hyj
                    simp [Ne.symm hyj]
                · intro x hx hxi
                  simp [Ne.symm hxi]
              calc
                _ =
                    (∑ x ∈ Finset.range d, ∑ y ∈ Finset.range d,
                      (pairCount ps f g x y : ℚ) * v.getD x 0 * v.getD y 0) +
                    (∑ x ∈ Finset.range d, ∑ y ∈ Finset.range d,
                      if i = x ∧ j = y then v.getD x 0 * v.getD y 0 else 0) := by
                        rw [hdelta]
                        ac_rfl
                _ = _ := hsplit.symm

lemma bumpArray_getD (a : Array Nat) (k q : Nat) (hk : k < a.size) :
    (bumpArray k a)[q]?.getD 0 =
      a[q]?.getD 0 + if k = q then 1 else 0 := by
  unfold bumpArray
  simp only [dif_pos hk, Array.getElem?_set]
  by_cases hq : k = q
  · subst q
    simp [hk]
  · simp [hq]

@[simp] lemma size_bumpArray (a : Array Nat) (k : Nat) :
    (bumpArray k a).size = a.size := by
  unfold bumpArray
  split <;> simp

lemma flat_index_eq_iff {a b i j d : Nat} (hb : b < d) (hj : j < d) :
    a * d + b = i * d + j ↔ a = i ∧ b = j := by
  constructor
  · intro h
    have hd : 0 < d := by omega
    have hmod := congrArg (fun n : Nat ↦ n % d) h
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hj] at hmod
    subst j
    exact ⟨Nat.mul_right_cancel hd (Nat.add_right_cancel h), rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma bumpTable_same_entry (s : MomentTables) (block : Block)
    (k a b i j : Nat) (hslot : blockSlot block = some k)
    (hk : k < s.size)
    (hrow : (tableArray s block).size = (blockKeys block).length ^ 2)
    (ha : a < (blockKeys block).length)
    (hb : b < (blockKeys block).length)
    (hi : i < (blockKeys block).length)
    (hj : j < (blockKeys block).length) :
    tableEntry (bumpTable s block a b) block i j =
      tableEntry s block i j + if a = i ∧ b = j then 1 else 0 := by
  let d := (blockKeys block).length
  have hrow' : s[k].size = d ^ 2 := by
    simpa [tableArray, hslot, hk, d] using hrow
  have hab' : a * d + b < s[k].size := by
    rw [hrow']
    dsimp [d] at ha hb ⊢
    nlinarith
  have hbump : bumpTable s block a b =
      s.set k (bumpArray (a * (blockKeys block).length + b) s[k]) := by
    unfold bumpTable
    rw [hslot]
    simp [hk]
  rw [hbump]
  unfold tableEntry tableArray
  rw [hslot]
  simp [hk]
  change (bumpArray (a * d + b) s[k])[i * d + j]?.getD 0 = _
  rw [bumpArray_getD _ _ _ hab']
  congr 1
  apply if_congr
  · exact flat_index_eq_iff hb hj
  · rfl
  · rfl

lemma TablesSized.set_same_size {s : MomentTables} (hs : TablesSized s)
    (k : Nat) (hk : k < s.size) (a : Array Nat) (ha : a.size = s[k].size) :
    TablesSized (s.set k a) := by
  rcases hs with ⟨hsize, hrows⟩
  constructor
  · simpa using hsize
  · intro q hq
    have hqs : q < s.size := by omega
    simp only [Array.getElem?_set]
    by_cases hkq : k = q
    · subst q
      simp only [if_true, Option.getD_some]
      rw [ha]
      simpa [hk] using hrows k hq
    · simp only [if_neg hkq]
      simpa [hqs] using hrows q hq

lemma blockSlot_lt {block : Block} {k : Nat} (h : blockSlot block = some k) :
    k < 10 := by
  cases block with
  | s0 => simp [blockSlot] at h; omega
  | s2 root => cases root <;> simp [blockSlot] at h <;> omega
  | u4 root =>
      by_cases hr0 : root = 0
      · subst root; simp [blockSlot] at h; omega
      by_cases hr1 : root = 1
      · subst root; simp [blockSlot] at h; omega
      by_cases hr3 : root = 3
      · subst root; simp [blockSlot] at h; omega
      by_cases hr7 : root = 7
      · subst root; simp [blockSlot] at h; omega
      by_cases hr12 : root = 12
      · subst root; simp [blockSlot] at h; omega
      by_cases hr13 : root = 13
      · subst root; simp [blockSlot] at h; omega
      by_cases hr30 : root = 30
      · subst root; simp [blockSlot] at h; omega
      simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at h

lemma blockSlot_size {block : Block} {k : Nat} (h : blockSlot block = some k) :
    tableSizes[k]?.getD 0 = (blockKeys block).length ^ 2 := by
  cases block with
  | s0 => simp [blockSlot] at h; subst k; decide
  | s2 root => cases root <;> simp [blockSlot] at h <;> subst k <;> decide
  | u4 root =>
      by_cases hr0 : root = 0
      · subst root; simp [blockSlot] at h; subst k; decide
      by_cases hr1 : root = 1
      · subst root; simp [blockSlot] at h; subst k; decide
      by_cases hr3 : root = 3
      · subst root; simp [blockSlot] at h; subst k; decide
      by_cases hr7 : root = 7
      · subst root; simp [blockSlot] at h; subst k; decide
      by_cases hr12 : root = 12
      · subst root; simp [blockSlot] at h; subst k; decide
      by_cases hr13 : root = 13
      · subst root; simp [blockSlot] at h; subst k; decide
      by_cases hr30 : root = 30
      · subst root; simp [blockSlot] at h; subst k; decide
      simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at h

lemma TablesSized.tableArray_size {s : MomentTables} (hs : TablesSized s)
    {block : Block} {k : Nat} (hslot : blockSlot block = some k) :
    (tableArray s block).size = (blockKeys block).length ^ 2 := by
  have hk10 := blockSlot_lt hslot
  have hk : k < s.size := by rw [hs.1]; exact hk10
  have hr := hs.2 k hk10
  simpa [tableArray, hslot, hk, blockSlot_size hslot] using hr

lemma optionPair_eq_some_iff (a b : Option Nat) (i j : Nat) :
    (match a, b with
      | some x, some y => some (x, y)
      | _, _ => none) = some (i, j) ↔ a = some i ∧ b = some j := by
  cases a <;> cases b <;> simp

lemma optionPair_match (a b : Option Nat) :
    (match a, b with
      | some x, some y => some (x, y)
      | _, _ => none) =
    (match (a, b) with
      | (some x, some y) => some (x, y)
      | _ => none) := by
  cases a <;> cases b <;> rfl

lemma featureIndexPair_eq_some_iff (block : Block) (m : Mask)
    (p : Fin 6 → Fin 6) (i j : Nat) :
    featureIndexPair block m p = some (i, j) ↔
      featureIndex block m p false = some i ∧
        featureIndex block m p true = some j := by
  cases block with
  | s0 =>
      simp only [featureIndexPair, featureIndex]
      split <;> simp_all
  | s2 root =>
      by_cases h : maskAdj m (p 0) (p 1) = root
      · simp only [featureIndexPair, featureIndex, h, if_true]
        split <;> simp_all
      · simp [featureIndexPair, featureIndex, h]
  | u4 root =>
      by_cases h : canonicalRootCode m (rootsOfPerm p) / 256 = root
      · simp only [featureIndexPair, featureIndex, canonicalRootMask,
          canonicalLeafProfile, h, if_true]
        split <;> simp_all
      · simp [featureIndexPair, featureIndex, canonicalRootMask,
          canonicalLeafProfile, h]

lemma bumpTable_other_entry (s : MomentTables) (updated query : Block)
    (ku kq a b i j : Nat) (hu : blockSlot updated = some ku)
    (hq : blockSlot query = some kq) (hku : ku < s.size) (hne : ku ≠ kq) :
    tableEntry (bumpTable s updated a b) query i j =
      tableEntry s query i j := by
  have hbump : bumpTable s updated a b =
      s.set ku (bumpArray (a * (blockKeys updated).length + b) s[ku]) := by
    unfold bumpTable
    rw [hu]
    simp [hku]
  rw [hbump]
  unfold tableEntry tableArray
  rw [hq]
  simp [hku, hne]

lemma bumpPair_same_entry (s : MomentTables) (block : Block) (k i j : Nat)
    (pair : Option (Nat × Nat)) (hs : TablesSized s)
    (hslot : blockSlot block = some k)
    (hi : i < (blockKeys block).length)
    (hj : j < (blockKeys block).length)
    (hpair : ∀ a b, pair = some (a, b) →
      a < (blockKeys block).length ∧ b < (blockKeys block).length) :
    tableEntry (bumpPair s block pair) block i j =
      tableEntry s block i j + if pair = some (i, j) then 1 else 0 := by
  cases hp : pair with
  | none => simp [bumpPair, hp]
  | some ab =>
      rcases ab with ⟨a, b⟩
      have hab := hpair a b hp
      have hk : k < s.size := by rw [hs.1]; exact blockSlot_lt hslot
      simp only [bumpPair]
      rw [bumpTable_same_entry s block k a b i j hslot hk
        (hs.tableArray_size hslot) hab.1 hab.2 hi hj]
      congr 1
      apply if_congr
      · simpa [hp]
      · rfl
      · rfl

lemma bumpPair_other_entry (s : MomentTables) (updated query : Block)
    (ku kq i j : Nat) (pair : Option (Nat × Nat))
    (hu : blockSlot updated = some ku) (hq : blockSlot query = some kq)
    (hku : ku < s.size) (hne : ku ≠ kq) :
    tableEntry (bumpPair s updated pair) query i j = tableEntry s query i j := by
  cases hp : pair with
  | none => simp [bumpPair, hp]
  | some ab =>
      rcases ab with ⟨a, b⟩
      simp only [bumpPair, hp]
      exact bumpTable_other_entry s updated query ku kq a b i j hu hq hku hne

lemma bumpPair_other_entry' (s : MomentTables) (updated query : Block)
    (kq i j : Nat) (pair : Option (Nat × Nat)) (hs : TablesSized s)
    (hq : blockSlot query = some kq)
    (hne : blockSlot updated ≠ some kq) :
    tableEntry (bumpPair s updated pair) query i j = tableEntry s query i j := by
  cases hu : blockSlot updated with
  | none =>
      cases hp : pair with
      | none => simp [bumpPair]
      | some ab =>
          rcases ab with ⟨a, b⟩
          simp only [bumpPair]
          have hb : bumpTable s updated a b = s := by
            unfold bumpTable
            rw [hu]
          rw [hb]
  | some ku =>
      have hku : ku < s.size := by rw [hs.1]; exact blockSlot_lt hu
      have hkune : ku ≠ kq := by
        intro h
        subst ku
        exact hne hu
      exact bumpPair_other_entry s updated query ku kq i j pair hu hq hku hkune

lemma TablesSized.bumpTable_preserved {s : MomentTables} (hs : TablesSized s)
    (block : Block) (i j : Nat) : TablesSized (bumpTable s block i j) := by
  cases hslot : blockSlot block with
  | none =>
      unfold bumpTable
      rw [hslot]
      exact hs
  | some k =>
      have hk10 : k < 10 := blockSlot_lt hslot
      have hk : k < s.size := by rw [hs.1]; exact hk10
      have hbump : bumpTable s block i j =
          s.set k (bumpArray (i * (blockKeys block).length + j) s[k]) := by
        unfold bumpTable
        rw [hslot]
        simp [hk]
      rw [hbump]
      exact hs.set_same_size k hk _ (size_bumpArray _ _)

lemma TablesSized.bumpPair_preserved {s : MomentTables} (hs : TablesSized s)
    (block : Block) (pair : Option (Nat × Nat)) :
    TablesSized (bumpPair s block pair) := by
  cases pair with
  | none => simpa [bumpPair] using hs
  | some ab =>
      rcases ab with ⟨i, j⟩
      simpa [bumpPair] using hs.bumpTable_preserved block i j

lemma blockSlot_u4_ne_s0 (root : Nat) : blockSlot (.u4 root) ≠ some 0 := by
  by_cases hr0 : root = 0
  · subst root; decide
  by_cases hr1 : root = 1
  · subst root; decide
  by_cases hr3 : root = 3
  · subst root; decide
  by_cases hr7 : root = 7
  · subst root; decide
  by_cases hr12 : root = 12
  · subst root; decide
  by_cases hr13 : root = 13
  · subst root; decide
  by_cases hr30 : root = 30
  · subst root; decide
  simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30]

lemma blockSlot_u4_ne_s2 (root : Nat) (edge : Bool) :
    blockSlot (.u4 root) ≠ blockSlot (.s2 edge) := by
  cases edge
  · by_cases hr0 : root = 0
    · subst root; decide
    by_cases hr1 : root = 1
    · subst root; decide
    by_cases hr3 : root = 3
    · subst root; decide
    by_cases hr7 : root = 7
    · subst root; decide
    by_cases hr12 : root = 12
    · subst root; decide
    by_cases hr13 : root = 13
    · subst root; decide
    by_cases hr30 : root = 30
    · subst root; decide
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30]
  · by_cases hr0 : root = 0
    · subst root; decide
    by_cases hr1 : root = 1
    · subst root; decide
    by_cases hr3 : root = 3
    · subst root; decide
    by_cases hr7 : root = 7
    · subst root; decide
    by_cases hr12 : root = 12
    · subst root; decide
    by_cases hr13 : root = 13
    · subst root; decide
    by_cases hr30 : root = 30
    · subst root; decide
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30]

lemma blockSlot_s0_ne_s2 (edge : Bool) :
    blockSlot .s0 ≠ blockSlot (.s2 edge) := by
  cases edge <;> decide

lemma blockSlot_s2_ne_s2 {left right : Bool} (h : left ≠ right) :
    blockSlot (.s2 left) ≠ blockSlot (.s2 right) := by
  cases left <;> cases right <;> simp_all [blockSlot]

lemma blockSlot_u4_injective_some {left right k : Nat}
    (hl : blockSlot (.u4 left) = some k)
    (hr : blockSlot (.u4 right) = some k) : left = right := by
  by_cases hl0 : left = 0
  · subst left
    simp [blockSlot] at hl
    subst k
    by_cases hr0 : right = 0
    · exact hr0.symm
    by_cases hr1 : right = 1
    · subst right; simp [blockSlot] at hr
    by_cases hr3 : right = 3
    · subst right; simp [blockSlot] at hr
    by_cases hr7 : right = 7
    · subst right; simp [blockSlot] at hr
    by_cases hr12 : right = 12
    · subst right; simp [blockSlot] at hr
    by_cases hr13 : right = 13
    · subst right; simp [blockSlot] at hr
    by_cases hr30 : right = 30
    · subst right; simp [blockSlot] at hr
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at hr
  by_cases hl1 : left = 1
  · subst left
    simp [blockSlot] at hl
    subst k
    by_cases hr0 : right = 0
    · subst right; simp [blockSlot] at hr
    by_cases hr1 : right = 1
    · exact hr1.symm
    by_cases hr3 : right = 3
    · subst right; simp [blockSlot] at hr
    by_cases hr7 : right = 7
    · subst right; simp [blockSlot] at hr
    by_cases hr12 : right = 12
    · subst right; simp [blockSlot] at hr
    by_cases hr13 : right = 13
    · subst right; simp [blockSlot] at hr
    by_cases hr30 : right = 30
    · subst right; simp [blockSlot] at hr
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at hr
  by_cases hl3 : left = 3
  · subst left
    simp [blockSlot] at hl
    subst k
    by_cases hr0 : right = 0
    · subst right; simp [blockSlot] at hr
    by_cases hr1 : right = 1
    · subst right; simp [blockSlot] at hr
    by_cases hr3 : right = 3
    · exact hr3.symm
    by_cases hr7 : right = 7
    · subst right; simp [blockSlot] at hr
    by_cases hr12 : right = 12
    · subst right; simp [blockSlot] at hr
    by_cases hr13 : right = 13
    · subst right; simp [blockSlot] at hr
    by_cases hr30 : right = 30
    · subst right; simp [blockSlot] at hr
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at hr
  by_cases hl7 : left = 7
  · subst left
    simp [blockSlot] at hl
    subst k
    by_cases hr0 : right = 0
    · subst right; simp [blockSlot] at hr
    by_cases hr1 : right = 1
    · subst right; simp [blockSlot] at hr
    by_cases hr3 : right = 3
    · subst right; simp [blockSlot] at hr
    by_cases hr7 : right = 7
    · exact hr7.symm
    by_cases hr12 : right = 12
    · subst right; simp [blockSlot] at hr
    by_cases hr13 : right = 13
    · subst right; simp [blockSlot] at hr
    by_cases hr30 : right = 30
    · subst right; simp [blockSlot] at hr
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at hr
  by_cases hl12 : left = 12
  · subst left
    simp [blockSlot] at hl
    subst k
    by_cases hr0 : right = 0
    · subst right; simp [blockSlot] at hr
    by_cases hr1 : right = 1
    · subst right; simp [blockSlot] at hr
    by_cases hr3 : right = 3
    · subst right; simp [blockSlot] at hr
    by_cases hr7 : right = 7
    · subst right; simp [blockSlot] at hr
    by_cases hr12 : right = 12
    · exact hr12.symm
    by_cases hr13 : right = 13
    · subst right; simp [blockSlot] at hr
    by_cases hr30 : right = 30
    · subst right; simp [blockSlot] at hr
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at hr
  by_cases hl13 : left = 13
  · subst left
    simp [blockSlot] at hl
    subst k
    by_cases hr0 : right = 0
    · subst right; simp [blockSlot] at hr
    by_cases hr1 : right = 1
    · subst right; simp [blockSlot] at hr
    by_cases hr3 : right = 3
    · subst right; simp [blockSlot] at hr
    by_cases hr7 : right = 7
    · subst right; simp [blockSlot] at hr
    by_cases hr12 : right = 12
    · subst right; simp [blockSlot] at hr
    by_cases hr13 : right = 13
    · exact hr13.symm
    by_cases hr30 : right = 30
    · subst right; simp [blockSlot] at hr
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at hr
  by_cases hl30 : left = 30
  · subst left
    simp [blockSlot] at hl
    subst k
    by_cases hr0 : right = 0
    · subst right; simp [blockSlot] at hr
    by_cases hr1 : right = 1
    · subst right; simp [blockSlot] at hr
    by_cases hr3 : right = 3
    · subst right; simp [blockSlot] at hr
    by_cases hr7 : right = 7
    · subst right; simp [blockSlot] at hr
    by_cases hr12 : right = 12
    · subst right; simp [blockSlot] at hr
    by_cases hr13 : right = 13
    · subst right; simp [blockSlot] at hr
    by_cases hr30 : right = 30
    · exact hr30.symm
    simp [blockSlot, hr0, hr1, hr3, hr7, hr12, hr13, hr30] at hr
  simp [blockSlot, hl0, hl1, hl3, hl7, hl12, hl13, hl30] at hl

lemma addOrderMoments_s0_entry (m : Mask) (s : MomentTables)
    (p : Fin 6 → Fin 6) (i j : Nat) (hs : TablesSized s)
    (hi : i < (blockKeys .s0).length) (hj : j < (blockKeys .s0).length) :
    tableEntry (addOrderMoments m s p) .s0 i j =
      tableEntry s .s0 i j +
        if featureIndexPair .s0 m p = some (i, j) then 1 else 0 := by
  let pair0 := featureIndexPair .s0 m p
  let s0 := bumpPair s .s0 pair0
  let rootEdge := maskAdj m (p 0) (p 1)
  let pair2 := featureIndexPair (.s2 rootEdge) m p
  let s2 := bumpPair s0 (.s2 rootEdge) pair2
  let roots := rootsOfPerm p
  let code := canonicalRootCode m roots
  let root := code / 256
  let pair4 :=
    match keyIndex (leafProfileAtCode m roots (p 4) code) (blockKeys (.u4 root)),
        keyIndex (leafProfileAtCode m roots (p 5) code) (blockKeys (.u4 root)) with
    | some a, some b => some (a, b)
    | _, _ => none
  change tableEntry (bumpPair s2 (.u4 root) pair4) .s0 i j = _
  rw [bumpPair_other_entry' s2 (.u4 root) .s0 0 i j pair4
    ((hs.bumpPair_preserved .s0 pair0).bumpPair_preserved (.s2 rootEdge) pair2)
    (by rfl) (blockSlot_u4_ne_s0 root)]
  rw [bumpPair_other_entry' s0 (.s2 rootEdge) .s0 0 i j pair2
    (hs.bumpPair_preserved .s0 pair0) (by rfl) (by cases rootEdge <;> decide)]
  rw [bumpPair_same_entry s .s0 0 i j pair0 hs (by rfl) hi hj]
  intro a b hab
  have hfeatures := (featureIndexPair_eq_some_iff .s0 m p a b).mp hab
  exact ⟨featureIndex_lt hfeatures.1, featureIndex_lt hfeatures.2⟩

lemma addOrderMoments_s2_entry (m : Mask) (s : MomentTables)
    (p : Fin 6 → Fin 6) (queryRoot : Bool) (k i j : Nat)
    (hs : TablesSized s) (hslot : blockSlot (.s2 queryRoot) = some k)
    (hi : i < (blockKeys (.s2 queryRoot)).length)
    (hj : j < (blockKeys (.s2 queryRoot)).length) :
    tableEntry (addOrderMoments m s p) (.s2 queryRoot) i j =
      tableEntry s (.s2 queryRoot) i j +
        if featureIndexPair (.s2 queryRoot) m p = some (i, j) then 1 else 0 := by
  let pair0 := featureIndexPair .s0 m p
  let s0 := bumpPair s .s0 pair0
  let rootEdge := maskAdj m (p 0) (p 1)
  let pair2 := featureIndexPair (.s2 rootEdge) m p
  let s2 := bumpPair s0 (.s2 rootEdge) pair2
  let roots := rootsOfPerm p
  let code := canonicalRootCode m roots
  let root := code / 256
  let pair4 :=
    match keyIndex (leafProfileAtCode m roots (p 4) code) (blockKeys (.u4 root)),
        keyIndex (leafProfileAtCode m roots (p 5) code) (blockKeys (.u4 root)) with
    | some a, some b => some (a, b)
    | _, _ => none
  change tableEntry (bumpPair s2 (.u4 root) pair4) (.s2 queryRoot) i j = _
  rw [bumpPair_other_entry' s2 (.u4 root) (.s2 queryRoot) k i j pair4
    ((TablesSized.bumpPair_preserved
      (TablesSized.bumpPair_preserved hs .s0 pair0) (.s2 rootEdge) pair2))
    hslot (by simpa [hslot] using blockSlot_u4_ne_s2 root queryRoot)]
  by_cases hmatch : rootEdge = queryRoot
  · subst queryRoot
    rw [bumpPair_same_entry s0 (.s2 rootEdge) k i j pair2
      (TablesSized.bumpPair_preserved hs .s0 pair0) hslot hi hj (by
        intro a b hab
        have hfeatures :=
          (featureIndexPair_eq_some_iff (.s2 rootEdge) m p a b).mp hab
        exact ⟨featureIndex_lt hfeatures.1, featureIndex_lt hfeatures.2⟩)]
    rw [bumpPair_other_entry' s .s0 (.s2 rootEdge) k i j pair0 hs hslot (by
      simpa [hslot] using blockSlot_s0_ne_s2 rootEdge)]
  · rw [bumpPair_other_entry' s0 (.s2 rootEdge) (.s2 queryRoot)
      k i j pair2 (TablesSized.bumpPair_preserved hs .s0 pair0) hslot (by
        simpa [hslot] using blockSlot_s2_ne_s2 hmatch)]
    rw [bumpPair_other_entry' s .s0 (.s2 queryRoot) k i j pair0 hs hslot (by
      simpa [hslot] using blockSlot_s0_ne_s2 queryRoot)]
    have hmask : maskAdj m (p 0) (p 1) = rootEdge := rfl
    have hnone : featureIndexPair (.s2 queryRoot) m p = none := by
      simp [featureIndexPair, hmask, hmatch]
    simp [hnone]

lemma addOrderMoments_u4_entry (m : Mask) (s : MomentTables)
    (p : Fin 6 → Fin 6) (queryRoot k i j : Nat)
    (hs : TablesSized s) (hslot : blockSlot (.u4 queryRoot) = some k)
    (hi : i < (blockKeys (.u4 queryRoot)).length)
    (hj : j < (blockKeys (.u4 queryRoot)).length) :
    tableEntry (addOrderMoments m s p) (.u4 queryRoot) i j =
      tableEntry s (.u4 queryRoot) i j +
        if featureIndexPair (.u4 queryRoot) m p = some (i, j) then 1 else 0 := by
  let pair0 := featureIndexPair .s0 m p
  let s0 := bumpPair s .s0 pair0
  let rootEdge := maskAdj m (p 0) (p 1)
  let pair2 := featureIndexPair (.s2 rootEdge) m p
  let s2 := bumpPair s0 (.s2 rootEdge) pair2
  let roots := rootsOfPerm p
  let code := canonicalRootCode m roots
  let root := code / 256
  let pair4 :=
    match keyIndex (leafProfileAtCode m roots (p 4) code) (blockKeys (.u4 root)),
        keyIndex (leafProfileAtCode m roots (p 5) code) (blockKeys (.u4 root)) with
    | some a, some b => some (a, b)
    | _, _ => none
  have hpairEq : pair4 = featureIndexPair (.u4 root) m p := by
    simp only [pair4, featureIndexPair, root, code, roots, if_pos]
    exact optionPair_match _ _
  change tableEntry (bumpPair s2 (.u4 root) pair4) (.u4 queryRoot) i j = _
  by_cases hmatch : root = queryRoot
  · subst queryRoot
    rw [bumpPair_same_entry s2 (.u4 root) k i j pair4
      ((hs.bumpPair_preserved .s0 pair0).bumpPair_preserved (.s2 rootEdge) pair2)
      hslot hi hj (by
        intro a b hab
        have hfeatures :=
          (featureIndexPair_eq_some_iff (.u4 root) m p a b).mp
            (hpairEq.symm ▸ hab)
        exact ⟨featureIndex_lt hfeatures.1, featureIndex_lt hfeatures.2⟩)]
    rw [bumpPair_other_entry' s0 (.s2 rootEdge) (.u4 root) k i j pair2
      (hs.bumpPair_preserved .s0 pair0) hslot (by
        simpa [hslot] using (blockSlot_u4_ne_s2 root rootEdge).symm)]
    rw [bumpPair_other_entry' s .s0 (.u4 root) k i j pair0 hs hslot (by
      have hu := blockSlot_u4_ne_s0 root
      rw [hslot] at hu
      simpa only [blockSlot, Option.some.injEq] using hu.symm)]
    rw [hpairEq]
  · have hother : blockSlot (.u4 root) ≠ some k := by
      intro hroot
      exact hmatch (blockSlot_u4_injective_some hroot hslot)
    rw [bumpPair_other_entry' s2 (.u4 root) (.u4 queryRoot) k i j pair4
      ((hs.bumpPair_preserved .s0 pair0).bumpPair_preserved (.s2 rootEdge) pair2)
      hslot hother]
    rw [bumpPair_other_entry' s0 (.s2 rootEdge) (.u4 queryRoot) k i j pair2
      (hs.bumpPair_preserved .s0 pair0) hslot (by
        simpa [hslot] using (blockSlot_u4_ne_s2 queryRoot rootEdge).symm)]
    rw [bumpPair_other_entry' s .s0 (.u4 queryRoot) k i j pair0 hs hslot (by
      have hu := blockSlot_u4_ne_s0 queryRoot
      rw [hslot] at hu
      simpa only [blockSlot, Option.some.injEq] using hu.symm)]
    have hnone : featureIndexPair (.u4 queryRoot) m p = none := by
      simp [featureIndexPair, canonicalRootMask, root, code, roots, hmatch]
    simp [hnone]

lemma addOrderMoments_entry (m : Mask) (s : MomentTables)
    (p : Fin 6 → Fin 6) (block : Block) (k i j : Nat)
    (hs : TablesSized s) (hslot : blockSlot block = some k)
    (hi : i < (blockKeys block).length)
    (hj : j < (blockKeys block).length) :
    tableEntry (addOrderMoments m s p) block i j =
      tableEntry s block i j +
        if featureIndexPair block m p = some (i, j) then 1 else 0 := by
  cases block with
  | s0 => exact addOrderMoments_s0_entry m s p i j hs hi hj
  | s2 root => exact addOrderMoments_s2_entry m s p root k i j hs hslot hi hj
  | u4 root => exact addOrderMoments_u4_entry m s p root k i j hs hslot hi hj

lemma addOrderMoments_sized (m : Mask) (s : MomentTables)
    (p : Fin 6 → Fin 6) (hs : TablesSized s) :
    TablesSized (addOrderMoments m s p) := by
  unfold addOrderMoments
  exact ((hs.bumpPair_preserved .s0 _).bumpPair_preserved (.s2 _) _).bumpPair_preserved (.u4 _) _

lemma foldl_addOrderMoments_entry (m : Mask) (orders : List (Fin 6 → Fin 6))
    (s : MomentTables) (block : Block) (k i j : Nat)
    (hs : TablesSized s) (hslot : blockSlot block = some k)
    (hi : i < (blockKeys block).length)
    (hj : j < (blockKeys block).length) :
    tableEntry (orders.foldl (addOrderMoments m) s) block i j =
      tableEntry s block i j +
        pairCount orders (fun p ↦ featureIndex block m p false)
          (fun p ↦ featureIndex block m p true) i j := by
  induction orders generalizing s with
  | nil => simp [pairCount]
  | cons p ps ih =>
      rw [List.foldl_cons]
      rw [ih (s := addOrderMoments m s p)
        (addOrderMoments_sized m s p hs)]
      rw [addOrderMoments_entry m s p block k i j hs hslot hi hj]
      rw [pairCount_cons]
      have hiff := featureIndexPair_eq_some_iff block m p i j
      by_cases hp : featureIndexPair block m p = some (i, j)
      · have hfeatures := hiff.mp hp
        simp [hp, hfeatures]
        omega
      · have hfeatures : ¬(featureIndex block m p false = some i ∧
            featureIndex block m p true = some j) := by
          exact fun h ↦ hp (hiff.mpr h)
        simp [hp, hfeatures]

lemma emptyMomentTables_entry (block : Block) (k i j : Nat)
    (hslot : blockSlot block = some k) :
    tableEntry emptyMomentTables block i j = 0 := by
  have hk : k < 10 := blockSlot_lt hslot
  interval_cases k <;>
    simp [tableEntry, tableArray, emptyMomentTables, hslot,
      Array.getElem?_replicate]
  all_goals split <;> simp

end Erdos128.C4Certificate
