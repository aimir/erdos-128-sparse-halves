import Erdos128.GraphRational

set_option linter.style.header false

/-!
# Finite semantics for the BCL rooted local cuts

The Balogh--Clemen--Lidický calculation constructs a random bipartition after
fixing a labelled root.  Every non-root vertex is classified by its adjacency
profile to the root, and the certificate prescribes the probability with which
that class is put on the first side of the cut.

This file gives that construction exact rational semantics.  It also proves
that its expected internal-edge cost is attained or improved by a deterministic
cut.  Consequently, later certificate data can be connected to the existing
`BCLCutCertificate` proposition without adding a probabilistic axiom.
-/

namespace Erdos128.BCLCertificate

open scoped BigOperators

noncomputable section

universe u

/-- A rooted local cut with `k` labelled roots.

`rootSide r = true` puts root `r` on the first side.  A non-root vertex whose
adjacency profile to the roots is `profile` is put on that side with probability
`classProbability profile`. -/
structure RootedCut (k : ℕ) where
  rootSide : Fin k → Bool
  classProbability : (Fin k → Bool) → ℚ

/-- Every class probability in a genuine random local cut lies in `[0,1]`. -/
def RootedCut.IsAdmissible {k : ℕ} (cut : RootedCut k) : Prop :=
  ∀ profile, 0 ≤ cut.classProbability profile ∧
    cut.classProbability profile ≤ 1

instance {k : ℕ} (cut : RootedCut k) : Decidable cut.IsAdmissible := by
  unfold RootedCut.IsAdmissible
  infer_instance

/-- An induced labelled copy of a root graph in a host graph. -/
structure InducedRooting {k : ℕ} {V : Type u}
    (rootGraph : SimpleGraph (Fin k)) (host : SimpleGraph V) where
  embedding : Fin k ↪ V
  induced : ∀ i j, rootGraph.Adj i j ↔ host.Adj (embedding i) (embedding j)

/-- The Boolean adjacency profile of a host vertex to a labelled root. -/
def adjacencyProfile {k : ℕ} {V : Type u}
    (host : SimpleGraph V) [DecidableRel host.Adj]
    (root : Fin k ↪ V) (v : V) : Fin k → Bool :=
  fun r ↦ decide (host.Adj v (root r))

/-- Find the unique root label of a host vertex, when it is a root vertex. -/
def rootIndex? {k : ℕ} {V : Type u} [DecidableEq V]
    (root : Fin k ↪ V) (v : V) : Option (Fin k) :=
  (Finset.univ : Finset (Fin k)).toList.find? fun r ↦ decide (root r = v)

/-- The probability assigned to a host vertex by a rooted local cut.

Root vertices receive their prescribed deterministic side.  Every other vertex
receives the probability attached to its adjacency profile. -/
def vertexProbability {k : ℕ} {V : Type u} [DecidableEq V]
    (host : SimpleGraph V) [DecidableRel host.Adj]
    (root : Fin k ↪ V) (cut : RootedCut k) (v : V) : ℚ :=
  match rootIndex? root v with
  | some r => if cut.rootSide r then 1 else 0
  | none => cut.classProbability (adjacencyProfile host root v)

/-- The bulk probability used by the flag-algebra limit calculation.

Unlike `vertexProbability`, this does not override the finitely many root
vertices.  The two versions differ by only `O(k |V|)` edge contributions and
therefore have the same normalized limit along balanced blow-ups. -/
def bulkVertexProbability {k : ℕ} {V : Type u}
    (host : SimpleGraph V) [DecidableRel host.Adj]
    (root : Fin k ↪ V) (cut : RootedCut k) (v : V) : ℚ :=
  cut.classProbability (adjacencyProfile host root v)

/-- Probability that two independently assigned vertices land on the same
side when their first-side probabilities are `p` and `q`. -/
def sameSideProbability (p q : ℚ) : ℚ :=
  p * q + (1 - p) * (1 - q)

/-- The expected number of edges internal to the two sides of an independent
random cut with first-side probability profile `p`. -/
def expectedInternalCost {V : Type u} [Fintype V] [DecidableEq V]
    (host : SimpleGraph V) [DecidableRel host.Adj] (p : V → ℚ) : ℚ :=
  edgeCost host p + edgeCost host (fun v ↦ 1 - p v)

/-- Exact finite expected cost of a rooted local cut, including its prescribed
assignments on the root vertices. -/
def rootedCutCost {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    (host : SimpleGraph V) [DecidableRel host.Adj]
    (root : Fin k ↪ V) (cut : RootedCut k) : ℚ :=
  expectedInternalCost host (vertexProbability host root cut)

/-- Bulk cost evaluated by the asymptotic flag-algebra calculation. -/
def bulkRootedCutCost {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    (host : SimpleGraph V) [DecidableRel host.Adj]
    (root : Fin k ↪ V) (cut : RootedCut k) : ℚ :=
  expectedInternalCost host (bulkVertexProbability host root cut)

theorem vertexProbability_mem_Icc {k : ℕ} {V : Type u} [DecidableEq V]
    (host : SimpleGraph V) [DecidableRel host.Adj]
    (root : Fin k ↪ V) (cut : RootedCut k) (hcut : cut.IsAdmissible)
    (v : V) :
    0 ≤ vertexProbability host root cut v ∧
      vertexProbability host root cut v ≤ 1 := by
  unfold vertexProbability
  split
  next r _ => cases cut.rootSide r <;> simp
  next _ => exact hcut _

theorem bulkVertexProbability_mem_Icc {k : ℕ} {V : Type u}
    (host : SimpleGraph V) [DecidableRel host.Adj]
    (root : Fin k ↪ V) (cut : RootedCut k) (hcut : cut.IsAdmissible)
    (v : V) :
    0 ≤ bulkVertexProbability host root cut v ∧
      bulkVertexProbability host root cut v ≤ 1 := by
  exact hcut _

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A symmetric weight on an unordered edge. -/
private def cutEdgeWeight (p : V → ℚ) : Sym2 V → ℚ :=
  Sym2.lift ⟨fun u v ↦ p u * p v, by
    intro u v
    ring⟩

omit [DecidableEq V] in
private lemma edgeCost_eq_sum_cutEdgeWeight
    (host : SimpleGraph V) [DecidableRel host.Adj] (p : V → ℚ) :
    edgeCost host p = ∑ e ∈ host.edgeFinset, cutEdgeWeight p e := by
  unfold edgeCost edgeBilin
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
      change (p u * p v + p v * p u) / 2 = p u * p v
      ring

/-- The expected cost is the sum of the same-side probabilities over the
unordered edges. -/
theorem expectedInternalCost_eq_sum
    (host : SimpleGraph V) [DecidableRel host.Adj] (p : V → ℚ) :
    expectedInternalCost host p =
      ∑ e ∈ host.edgeFinset,
        Sym2.lift ⟨fun u v : V ↦ sameSideProbability (p u) (p v), by
          intro a b
          unfold sameSideProbability
          ring⟩ e := by
  unfold expectedInternalCost
  rw [edgeCost_eq_sum_cutEdgeWeight, edgeCost_eq_sum_cutEdgeWeight,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
      simp only [cutEdgeWeight, Sym2.lift_mk]
      unfold sameSideProbability
      ring

private lemma edgeCost_update_affine
    (host : SimpleGraph V) [DecidableRel host.Adj] (p : V → ℚ) (v : V) :
    edgeCost host p =
      p v * edgeCost host (Function.update p v 1) +
        (1 - p v) * edgeCost host (Function.update p v 0) := by
  classical
  rw [edgeCost_eq_sum_cutEdgeWeight, edgeCost_eq_sum_cutEdgeWeight,
    edgeCost_eq_sum_cutEdgeWeight]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ u w =>
      have huw : host.Adj u w := by simpa using he
      by_cases hu : u = v <;> by_cases hw : w = v
      · subst u
        subst w
        exact False.elim (huw.ne rfl)
      · simp [cutEdgeWeight, hu, hw]
      · simp [cutEdgeWeight, hu, hw]
        ring
      · simp [cutEdgeWeight, hu, hw]
        ring

private lemma expectedInternalCost_update_affine
    (host : SimpleGraph V) [DecidableRel host.Adj] (p : V → ℚ) (v : V) :
    expectedInternalCost host p =
      p v * expectedInternalCost host (Function.update p v 1) +
        (1 - p v) * expectedInternalCost host (Function.update p v 0) := by
  have hcompl0 :
      Function.update (fun w ↦ 1 - p w) v 1 =
        fun w ↦ 1 - Function.update p v 0 w := by
    funext w
    by_cases hw : w = v <;> simp [Function.update, hw]
  have hcompl1 :
      Function.update (fun w ↦ 1 - p w) v 0 =
        fun w ↦ 1 - Function.update p v 1 w := by
    funext w
    by_cases hw : w = v <;> simp [Function.update, hw]
  unfold expectedInternalCost
  rw [edgeCost_update_affine host p v,
    edgeCost_update_affine host (fun w ↦ 1 - p w) v]
  rw [hcompl0, hcompl1]
  ring

private lemma exists_coordinate_rounding
    (host : SimpleGraph V) [DecidableRel host.Adj] (p : V → ℚ)
    (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1) (v : V) :
    ∃ q : V → ℚ,
      (∀ w, 0 ≤ q w ∧ q w ≤ 1) ∧
      (q v = 0 ∨ q v = 1) ∧
      expectedInternalCost host q ≤ expectedInternalCost host p ∧
      ∀ w, w ≠ v → q w = p w := by
  classical
  let p0 := Function.update p v 0
  let p1 := Function.update p v 1
  have hp0 : ∀ w, 0 ≤ p0 w ∧ p0 w ≤ 1 := by
    intro w
    by_cases hw : w = v
    · subst w
      simp [p0]
    · simpa [p0, Function.update_of_ne hw] using hp w
  have hp1 : ∀ w, 0 ≤ p1 w ∧ p1 w ≤ 1 := by
    intro w
    by_cases hw : w = v
    · subst w
      simp [p1]
    · simpa [p1, Function.update_of_ne hw] using hp w
  have haff := expectedInternalCost_update_affine host p v
  by_cases hle : expectedInternalCost host p1 ≤ expectedInternalCost host p0
  · refine ⟨p1, hp1, Or.inr (by simp [p1]), ?_, ?_⟩
    · have hnonneg :
          0 ≤ (1 - p v) *
            (expectedInternalCost host p0 - expectedInternalCost host p1) :=
        mul_nonneg (sub_nonneg.mpr (hp v).2) (sub_nonneg.mpr hle)
      dsimp [p0, p1] at haff ⊢
      nlinarith
    · intro w hw
      simp [p1, Function.update_of_ne hw]
  · have hle' : expectedInternalCost host p0 ≤ expectedInternalCost host p1 :=
      le_of_not_ge hle
    refine ⟨p0, hp0, Or.inl (by simp [p0]), ?_, ?_⟩
    · have hnonneg :
          0 ≤ p v *
            (expectedInternalCost host p1 - expectedInternalCost host p0) :=
        mul_nonneg (hp v).1 (sub_nonneg.mpr hle')
      dsimp [p0, p1] at haff ⊢
      nlinarith
    · intro w hw
      simp [p0, Function.update_of_ne hw]

private lemma exists_rounding_on
    (host : SimpleGraph V) [DecidableRel host.Adj] (S : Finset V)
    (p : V → ℚ) (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1) :
    ∃ q : V → ℚ,
      (∀ w, 0 ≤ q w ∧ q w ≤ 1) ∧
      (∀ w ∈ S, q w = 0 ∨ q w = 1) ∧
      expectedInternalCost host q ≤ expectedInternalCost host p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p, hp, by simp, le_rfl⟩
  | @insert v S hv ih =>
      obtain ⟨q, hq, hqint, hqcost⟩ := ih
      obtain ⟨r, hr, hrv, hrcost, hrother⟩ :=
        exists_coordinate_rounding host q hq v
      refine ⟨r, hr, ?_, hrcost.trans hqcost⟩
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hrv
      · rw [hrother w (by rintro rfl; exact hv hw)]
        exact hqint w hw

private lemma expectedInternalCost_indicator
    (host : SimpleGraph V) [DecidableRel host.Adj] (S : Finset V) :
    expectedInternalCost host (finsetIndicator S) =
      ((edgeCountOn host S + edgeCountOn host Sᶜ : ℕ) : ℚ) := by
  have hcompl : (fun v ↦ 1 - finsetIndicator S v) =
      finsetIndicator Sᶜ := by
    funext v
    by_cases hv : v ∈ S <;> simp [finsetIndicator, hv]
  unfold expectedInternalCost
  rw [hcompl, edgeCost_finsetIndicator, edgeCost_finsetIndicator]
  norm_num

/-- Independent random assignment never beats the best deterministic cut:
there is an integral cut with no larger internal-edge count. -/
theorem exists_cut_le_expectedInternalCost
    (host : SimpleGraph V) [DecidableRel host.Adj] (p : V → ℚ)
    (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1) :
    ∃ S : Finset V,
      ((edgeCountOn host S + edgeCountOn host Sᶜ : ℕ) : ℚ) ≤
        expectedInternalCost host p := by
  obtain ⟨q, hq, hqint, hqcost⟩ :=
    exists_rounding_on host Finset.univ p hp
  let S : Finset V := Finset.univ.filter fun v ↦ q v = 1
  have hq_indicator : q = finsetIndicator S := by
    funext v
    have hv := hqint v (Finset.mem_univ v)
    rcases hv with hv | hv
    · simp [S, finsetIndicator, hv]
    · simp [S, finsetIndicator, hv]
  refine ⟨S, ?_⟩
  rw [← expectedInternalCost_indicator host S, ← hq_indicator]
  exact hqcost

/-- Every admissible rooted local cut produces an actual cut no more expensive
than its exact rational expected cost. -/
theorem exists_cut_le_rootedCutCost {k : ℕ}
    (host : SimpleGraph V) [DecidableRel host.Adj]
    (root : Fin k ↪ V) (cut : RootedCut k) (hcut : cut.IsAdmissible) :
    ∃ S : Finset V,
      ((edgeCountOn host S + edgeCountOn host Sᶜ : ℕ) : ℚ) ≤
        rootedCutCost host root cut := by
  exact exists_cut_le_expectedInternalCost host _
    (vertexProbability_mem_Icc host root cut hcut)

end

end Erdos128.BCLCertificate
