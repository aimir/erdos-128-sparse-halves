import Erdos128.C4Certificate.Moments

namespace Erdos128.C4Certificate

open scoped BigOperators

def tableQuadratic (s : MomentTables) (t : RankOneTerm) : ℚ :=
  ∑ i ∈ Finset.range (blockKeys t.block).length,
    ∑ j ∈ Finset.range (blockKeys t.block).length,
      (tableEntry s t.block i j : ℚ) * t.vector.getD i 0 * t.vector.getD j 0

def sosFromTables (s : MomentTables) : ℚ :=
  (certificateTerms.map fun t ↦ t.weight * tableQuadratic s t).sum

lemma sum_map_mul_left {P : Type*} (a : ℚ) (l : List P) (f : P → ℚ) :
    (l.map fun x ↦ a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_add {P : Type*} (l : List P) (f g : P → ℚ) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_swap {P Q : Type*} (l : List P) (r : List Q) (f : P → Q → ℚ) :
    (l.map fun x ↦ (r.map fun y ↦ f x y).sum).sum =
      (r.map fun y ↦ (l.map fun x ↦ f x y).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← sum_map_add]

lemma termAt_sum_eq_tableQuadratic (m : Mask) (t : RankOneTerm)
    (k : Nat) (hslot : blockSlot t.block = some k) :
    (allOrders.map fun p ↦ termAt t m p).sum =
      t.weight * tableQuadratic (momentTables m) t := by
  have hsum := sum_optValue_mul_eq_pairCounts allOrders
    (fun p ↦ featureIndex t.block m p false)
    (fun p ↦ featureIndex t.block m p true)
    t.vector (blockKeys t.block).length
    (fun p i h ↦ featureIndex_lt h) (fun p i h ↦ featureIndex_lt h)
  calc
    (allOrders.map fun p ↦ termAt t m p).sum =
        (allOrders.map fun p ↦ t.weight *
          (optValue t.vector (featureIndex t.block m p false) *
            optValue t.vector (featureIndex t.block m p true))).sum := by
          congr 1
          apply List.map_congr_left
          intro p hp
          change t.weight * optValue t.vector (featureIndex t.block m p false) *
              optValue t.vector (featureIndex t.block m p true) = _
          rw [mul_assoc]
    _ = t.weight * (allOrders.map fun p ↦
          optValue t.vector (featureIndex t.block m p false) *
            optValue t.vector (featureIndex t.block m p true)).sum :=
          sum_map_mul_left _ _ _
    _ = t.weight * (∑ i ∈ Finset.range (blockKeys t.block).length,
          ∑ j ∈ Finset.range (blockKeys t.block).length,
            (pairCount allOrders (fun p ↦ featureIndex t.block m p false)
              (fun p ↦ featureIndex t.block m p true) i j : ℚ) *
                t.vector.getD i 0 * t.vector.getD j 0) := by rw [hsum]
    _ = t.weight * tableQuadratic (momentTables m) t := by
      unfold tableQuadratic
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [momentTables_entry_eq_momentCount m t.block k i j hslot
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
      rfl

lemma certificateTerms_blockSlot (t : RankOneTerm) (ht : t ∈ certificateTerms) :
    ∃ k, blockSlot t.block = some k := by
  norm_num [certificateTerms, blockSlot] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp [blockSlot]

theorem sosCoefficient_eq_sosFromTables (m : Mask) :
    sosCoefficient m = sosFromTables (momentTables m) := by
  rw [sosCoefficient, sum_map_swap]
  unfold sosFromTables
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨k, hk⟩ := certificateTerms_blockSlot t ht
  exact termAt_sum_eq_tableQuadratic m t k hk

def sparseDenseEntry (d : Nat) (entries : List MomentEntry) (i j : Nat) : Nat :=
  if i * d + j < d * d then
    (entries.filter (fun e ↦ e.i * d + e.j = i * d + j)).map MomentEntry.count |>.sum
  else 0

lemma denseArray_getD_eq_sparseDenseEntry (d : Nat) (entries : List MomentEntry)
    (i j : Nat) :
    (denseArray d entries)[i * d + j]?.getD 0 = sparseDenseEntry d entries i j := by
  unfold denseArray sparseDenseEntry
  by_cases h : i * d + j < d * d
  · rw [Array.getElem?_eq_getElem (by simpa using h)]
    simp [h]
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    simp [h]

lemma tableEntry_mkMomentTables_s0
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        .s0 i j = sparseDenseEntry 3 s0 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 3 s0 i j

lemma tableEntry_mkMomentTables_s20
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.s2 false) i j = sparseDenseEntry 15 s20 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 15 s20 i j

lemma tableEntry_mkMomentTables_s21
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.s2 true) i j = sparseDenseEntry 10 s21 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 10 s21 i j

lemma tableEntry_mkMomentTables_u40
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.u4 0) i j = sparseDenseEntry 16 u40 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 16 u40 i j

lemma tableEntry_mkMomentTables_u41
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.u4 1) i j = sparseDenseEntry 12 u41 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 12 u41 i j

lemma tableEntry_mkMomentTables_u43
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.u4 3) i j = sparseDenseEntry 10 u43 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 10 u43 i j

lemma tableEntry_mkMomentTables_u47
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.u4 7) i j = sparseDenseEntry 9 u47 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 9 u47 i j

lemma tableEntry_mkMomentTables_u412
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.u4 12) i j = sparseDenseEntry 9 u412 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 9 u412 i j

lemma tableEntry_mkMomentTables_u413
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.u4 13) i j = sparseDenseEntry 8 u413 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 8 u413 i j

lemma tableEntry_mkMomentTables_u430
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (i j : Nat) :
    tableEntry (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
        (.u4 30) i j = sparseDenseEntry 7 u430 i j := by
  simp [tableEntry, tableArray, mkMomentTables, blockSlot]
  exact denseArray_getD_eq_sparseDenseEntry 7 u430 i j

def sparseQuadratic (entries : List MomentEntry) (v : List ℚ) : ℚ :=
  (entries.map fun e ↦ (e.count : ℚ) * v.getD e.i 0 * v.getD e.j 0).sum

lemma sparseDenseEntry_cons_of_lt (d : Nat) (e : MomentEntry)
    (entries : List MomentEntry) (i j : Nat)
    (hei : e.i < d) (hej : e.j < d) (hi : i < d) (hj : j < d) :
    sparseDenseEntry d (e :: entries) i j =
      sparseDenseEntry d entries i j +
        if e.i = i ∧ e.j = j then e.count else 0 := by
  have hq : i * d + j < d * d := by nlinarith
  unfold sparseDenseEntry
  rw [if_pos hq, if_pos hq]
  by_cases hflat : e.i * d + e.j = i * d + j
  · have hij := (flat_index_eq_iff hej hj).mp hflat
    simp [hflat, hij, Nat.add_comm]
  · have hij : ¬(e.i = i ∧ e.j = j) := by
      exact fun h ↦ hflat ((flat_index_eq_iff hej hj).mpr h)
    simp [hflat, hij]

theorem sparseDenseEntry_quadratic_eq (d : Nat) (entries : List MomentEntry)
    (v : List ℚ)
    (hvalid : ∀ e ∈ entries, e.i < d ∧ e.j < d) :
    (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
      (sparseDenseEntry d entries i j : ℚ) * v.getD i 0 * v.getD j 0) =
      sparseQuadratic entries v := by
  induction entries with
  | nil => simp [sparseDenseEntry, sparseQuadratic]
  | cons e es ih =>
      have he : e.i < d ∧ e.j < d := hvalid e (by simp)
      have hes : ∀ x ∈ es, x.i < d ∧ x.j < d := by
        intro x hx
        exact hvalid x (by simp [hx])
      have hsplit :
          (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
            (sparseDenseEntry d (e :: es) i j : ℚ) * v.getD i 0 * v.getD j 0) =
          (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
            (sparseDenseEntry d es i j : ℚ) * v.getD i 0 * v.getD j 0) +
          (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
            (if e.i = i ∧ e.j = j then (e.count : ℚ) * v.getD i 0 * v.getD j 0
              else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [sparseDenseEntry_cons_of_lt d e es i j he.1 he.2
          (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
        push_cast
        by_cases h : e.i = i ∧ e.j = j <;> simp [h]
        all_goals ring
      have hdelta :
          (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
            (if e.i = i ∧ e.j = j then (e.count : ℚ) * v.getD i 0 * v.getD j 0
              else 0)) =
            (e.count : ℚ) * v.getD e.i 0 * v.getD e.j 0 := by
        rw [Finset.sum_eq_single_of_mem e.i (Finset.mem_range.mpr he.1)]
        · simp only [true_and]
          rw [Finset.sum_eq_single_of_mem e.j (Finset.mem_range.mpr he.2)]
          · simp
          · intro j hj hne
            simp [Ne.symm hne]
        · intro i hi hne
          simp [Ne.symm hne]
      rw [hsplit, ih hes, hdelta]
      simp only [sparseQuadratic, List.map_cons, List.sum_cons]
      ac_rfl

lemma tableQuadratic_mkMomentTables_s0
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ s0, e.i < 3 ∧ e.j < 3) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.s0, weight, v⟩ = sparseQuadratic s0 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_s0]
  exact sparseDenseEntry_quadratic_eq 3 s0 v hvalid

lemma tableQuadratic_mkMomentTables_s20
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ s20, e.i < 15 ∧ e.j < 15) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.s2 false, weight, v⟩ = sparseQuadratic s20 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_s20]
  exact sparseDenseEntry_quadratic_eq 15 s20 v hvalid

lemma tableQuadratic_mkMomentTables_s21
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ s21, e.i < 10 ∧ e.j < 10) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.s2 true, weight, v⟩ = sparseQuadratic s21 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_s21]
  exact sparseDenseEntry_quadratic_eq 10 s21 v hvalid

lemma tableQuadratic_mkMomentTables_u40
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ u40, e.i < 16 ∧ e.j < 16) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.u4 0, weight, v⟩ = sparseQuadratic u40 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_u40]
  exact sparseDenseEntry_quadratic_eq 16 u40 v hvalid

lemma tableQuadratic_mkMomentTables_u41
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ u41, e.i < 12 ∧ e.j < 12) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.u4 1, weight, v⟩ = sparseQuadratic u41 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_u41]
  exact sparseDenseEntry_quadratic_eq 12 u41 v hvalid

lemma tableQuadratic_mkMomentTables_u43
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ u43, e.i < 10 ∧ e.j < 10) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.u4 3, weight, v⟩ = sparseQuadratic u43 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_u43]
  exact sparseDenseEntry_quadratic_eq 10 u43 v hvalid

lemma tableQuadratic_mkMomentTables_u47
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ u47, e.i < 9 ∧ e.j < 9) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.u4 7, weight, v⟩ = sparseQuadratic u47 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_u47]
  exact sparseDenseEntry_quadratic_eq 9 u47 v hvalid

lemma tableQuadratic_mkMomentTables_u412
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ u412, e.i < 9 ∧ e.j < 9) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.u4 12, weight, v⟩ = sparseQuadratic u412 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_u412]
  exact sparseDenseEntry_quadratic_eq 9 u412 v hvalid

lemma tableQuadratic_mkMomentTables_u413
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ u413, e.i < 8 ∧ e.j < 8) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.u4 13, weight, v⟩ = sparseQuadratic u413 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_u413]
  exact sparseDenseEntry_quadratic_eq 8 u413 v hvalid

lemma tableQuadratic_mkMomentTables_u430
    (s0 s20 s21 u40 u41 u43 u47 u412 u413 u430 : List MomentEntry)
    (weight : ℚ) (v : List ℚ)
    (hvalid : ∀ e ∈ u430, e.i < 7 ∧ e.j < 7) :
    tableQuadratic
      (mkMomentTables s0 s20 s21 u40 u41 u43 u47 u412 u413 u430)
      ⟨.u4 30, weight, v⟩ = sparseQuadratic u430 v := by
  unfold tableQuadratic
  simp only [blockKeys, List.length_cons, List.length_nil, Nat.reduceAdd]
  simp_rw [tableEntry_mkMomentTables_u430]
  exact sparseDenseEntry_quadratic_eq 7 u430 v hvalid


def maskAdjN (m : Mask) (i j : Fin 6) : Nat :=
  if maskAdj m i j then 1 else 0

def cycleAtCount (m : Mask) (p : Fin 6 → Fin 6) : Nat :=
  maskAdjN m (p 0) (p 1) * maskAdjN m (p 1) (p 2) *
    maskAdjN m (p 2) (p 3) * maskAdjN m (p 3) (p 0)

def matchingAtCount (m : Mask) (p : Fin 6 → Fin 6) : Nat :=
  maskAdjN m (p 0) (p 1) * maskAdjN m (p 2) (p 3) *
    maskAdjN m (p 4) (p 5)

def edgeAtCount (m : Mask) (p : Fin 6 → Fin 6) : Nat :=
  maskAdjN m (p 0) (p 1)

def cycleCountFor (orders : List (Fin 6 → Fin 6)) (m : Mask) : Nat :=
  (orders.map (cycleAtCount m)).sum

def matchingCountFor (orders : List (Fin 6 → Fin 6)) (m : Mask) : Nat :=
  (orders.map (matchingAtCount m)).sum

def edgeCountFor (orders : List (Fin 6 → Fin 6)) (m : Mask) : Nat :=
  (orders.map (edgeAtCount m)).sum

def targetCounts (m : Mask) : Nat × Nat × Nat :=
  (cycleCountFor allOrders m, matchingCountFor allOrders m,
    edgeCountFor allOrders m)

lemma natCast_maskAdjN (m : Mask) (i j : Fin 6) :
    (maskAdjN m i j : ℚ) = maskAdjQ m i j := by
  unfold maskAdjN maskAdjQ
  split <;> rfl

lemma targetAt_eq_counts (m : Mask) (p : Fin 6 → Fin 6) :
    targetAt m p = (cycleAtCount m p : ℚ) - (matchingAtCount m p : ℚ) +
      c4FlagGamma * (edgeAtCount m p : ℚ) := by
  unfold targetAt cycleAtCount matchingAtCount edgeAtCount
  push_cast
  simp only [natCast_maskAdjN]

lemma targetSum_eq_counts (orders : List (Fin 6 → Fin 6)) (m : Mask) :
    (orders.map (targetAt m)).sum =
      (cycleCountFor orders m : ℚ) - (matchingCountFor orders m : ℚ) +
        c4FlagGamma * (edgeCountFor orders m : ℚ) := by
  induction orders with
  | nil => simp [cycleCountFor, matchingCountFor, edgeCountFor]
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [targetAt_eq_counts, ih]
      simp only [cycleCountFor, matchingCountFor, edgeCountFor, List.map_cons,
        List.sum_cons, Nat.cast_add]
      ring

theorem targetCoefficient_eq_targetCounts (m : Mask) :
    targetCoefficient m = (targetCounts m).1 +
      (-(targetCounts m).2.1) + c4FlagGamma * (targetCounts m).2.2 := by
  rw [targetCoefficient, targetSum_eq_counts]
  simp only [targetCounts, sub_eq_add_neg]


end Erdos128.C4Certificate
