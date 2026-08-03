import Erdos128.C4Certificate.TupleSums
import Erdos128.C4Certificate.Soundness

set_option linter.style.header false

/-!
# Per-order expansion of the C4 target

At one fixed label order, summing the three target monomials over all
with-replacement six-tuples produces `n² hom(C₄,G)`, `(2m)³`, and
`2m n⁴`.  Relabelling proves the same identity for any permutation of the
six positions.

This module deliberately contains neither the literal 720-order enumeration
nor the aggregate `targetCoefficient`; those appear only in
`TargetAveraging`.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

lemma graphAdjQ_comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    graphAdjQ G u v = graphAdjQ G v u := by
  simp [graphAdjQ, G.adj_comm]

/-- The cycle monomial read directly from a six-tuple. -/
def sampledCycleTerm (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) : ℚ :=
  graphAdjQ G (x 0) (x 1) * graphAdjQ G (x 1) (x 2) *
    graphAdjQ G (x 2) (x 3) * graphAdjQ G (x 3) (x 0)

/-- The three-disjoint-edge monomial read directly from a six-tuple. -/
def sampledMatchingTerm (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) : ℚ :=
  graphAdjQ G (x 0) (x 1) * graphAdjQ G (x 2) (x 3) *
    graphAdjQ G (x 4) (x 5)

/-- The single-edge monomial read directly from a six-tuple. -/
def sampledEdgeTerm (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) : ℚ :=
  graphAdjQ G (x 0) (x 1)

lemma targetAt_inducedMask_identityOrder
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Fin 6 → V) :
    targetAt (inducedMask G x) identityOrder =
      sampledCycleTerm G x - sampledMatchingTerm G x +
        c4FlagGamma * sampledEdgeTerm G x := by
  simp [targetAt, sampledCycleTerm, sampledMatchingTerm, sampledEdgeTerm,
    identityOrder]

/-- The two unused coordinates supply the factor `n²` in the cycle term. -/
theorem sum_sampledCycleTerm (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : Fin 6 → V, sampledCycleTerm G x) =
      (Fintype.card V : ℚ) ^ 2 * c4Hom G := by
  rw [sum_sample6, c4Hom_eq_fourfold_sum]
  simp only [sampledCycleTerm, sample6_zero, sample6_one, sample6_two,
    sample6_three, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  rw [graphAdjQ_comm G a d, graphAdjQ_comm G d c,
    graphAdjQ_comm G c b, graphAdjQ_comm G b a]
  ring

/-- The matching monomial factors as the cube of the ordered adjacency sum. -/
theorem sum_sampledMatchingTerm (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : Fin 6 → V, sampledMatchingTerm G x) =
      (2 * (G.edgeFinset.card : ℚ)) ^ 3 := by
  rw [sum_sample6]
  simp only [sampledMatchingTerm, sample6_zero, sample6_one, sample6_two,
    sample6_three, sample6_four, sample6_five]
  calc
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
      graphAdjQ G a b * graphAdjQ G c d * graphAdjQ G e f) =
        (∑ a : V, ∑ b : V, graphAdjQ G a b) ^ 3 := by
      rw [pow_succ, pow_two]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f hf
      ring
    _ = _ := by rw [sum_graphAdjQ_eq_twice_card_edges]

/-- The four unused coordinates supply `n⁴` in the edge term. -/
theorem sum_sampledEdgeTerm (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : Fin 6 → V, sampledEdgeTerm G x) =
      (Fintype.card V : ℚ) ^ 4 *
        (2 * (G.edgeFinset.card : ℚ)) := by
  rw [sum_sample6]
  simp only [sampledEdgeTerm, sample6_zero, sample6_one]
  calc
    (∑ a : V, ∑ b : V, ∑ c : V, ∑ d : V, ∑ e : V, ∑ f : V,
      graphAdjQ G a b) =
        (Fintype.card V : ℚ) ^ 4 *
          (∑ a : V, ∑ b : V, graphAdjQ G a b) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [Finset.mul_sum]
      ring
    _ = _ := by rw [sum_graphAdjQ_eq_twice_card_edges]

/-- The identity-order target has exactly the denominator-cleared C4
polynomial as its global sum. -/
theorem sum_targetAt_inducedMask_identityOrder
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x : Fin 6 → V,
      targetAt (inducedMask G x) identityOrder) =
      (Fintype.card V : ℚ) ^ 2 * c4Hom G -
        8 * (G.edgeFinset.card : ℚ) ^ 3 +
        2 * c4FlagGamma * (G.edgeFinset.card : ℚ) *
          (Fintype.card V : ℚ) ^ 4 := by
  simp_rw [targetAt_inducedMask_identityOrder]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sampledCycleTerm, sum_sampledMatchingTerm, sum_sampledEdgeTerm]
  ring

/-- Relabelling sampled positions moves a target summand to the identity
order. -/
theorem targetAt_inducedMask_perm (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : Fin 6 → V) (sigma : Equiv.Perm (Fin 6)) :
    targetAt (inducedMask G x) sigma =
      targetAt (inducedMask G (x ∘ sigma)) identityOrder := by
  calc
    targetAt (inducedMask G x) sigma =
        targetAt (inducedMask G x) (sigma ∘ identityOrder) := by
      rfl
    _ = targetAt
        (pointwiseRelabelMask (inducedMask G x) sigma) identityOrder :=
      (targetAt_pointwiseRelabelMask
        (inducedMask G x) sigma identityOrder).symm
    _ = targetAt (inducedMask G (x ∘ sigma)) identityOrder := by
      rw [inducedMask_comp_perm]

theorem sum_targetAt_inducedMask_perm (G : SimpleGraph V)
    [DecidableRel G.Adj] (sigma : Equiv.Perm (Fin 6)) :
    (∑ x : Fin 6 → V, targetAt (inducedMask G x) sigma) =
      ∑ x : Fin 6 → V,
        targetAt (inducedMask G x) identityOrder := by
  simp_rw [targetAt_inducedMask_perm G]
  let reindex : (Fin 6 → V) ≃ (Fin 6 → V) :=
    Equiv.arrowCongr sigma.symm (Equiv.refl V)
  have hsum := reindex.sum_comp
    (fun x : Fin 6 → V => targetAt (inducedMask G x) identityOrder)
  simpa [reindex, Equiv.arrowCongr_apply, Function.comp_def] using hsum

end

end Erdos128.C4Certificate
