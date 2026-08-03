import Erdos128.C4Certificate.OrderFactsLight
import Erdos128.C4Certificate.TargetAveragingCore

set_option linter.style.header false

/-!
# Global expansion of the C4 target coefficient

The single-order polynomial expansion and permutation reindexing live in
`TargetAveragingCore`.  This compatibility module loads the checked 720-order
enumeration only to prove the final aggregate identity.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma fintype_sum_list_target {P : Type*} (l : List P)
    (F : (Fin 6 → V) → P → ℚ) :
    (∑ x : Fin 6 → V, (l.map (F x)).sum) =
      (l.map fun p => ∑ x : Fin 6 → V, F x p).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The total target coefficient is 720 times the identity-order sum. -/
theorem sum_targetCoefficient_inducedMask (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ x : Fin 6 → V, targetCoefficient (inducedMask G x)) =
      (720 : ℚ) *
        ((Fintype.card V : ℚ) ^ 2 * c4Hom G -
          8 * (G.edgeFinset.card : ℚ) ^ 3 +
          2 * c4FlagGamma * (G.edgeFinset.card : ℚ) *
            (Fintype.card V : ℚ) ^ 4) := by
  unfold targetCoefficient
  rw [fintype_sum_list_target]
  calc
    (allOrders.map fun p =>
        ∑ x : Fin 6 → V, targetAt (inducedMask G x) p).sum =
        (allOrders.map fun _ =>
          ∑ x : Fin 6 → V,
            targetAt (inducedMask G x) identityOrder).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      let sigma : Equiv.Perm (Fin 6) :=
        Equiv.ofBijective p (sampleOrders_bijective p hp)
      have hsigma : (sigma : Fin 6 → Fin 6) = p := rfl
      rw [← hsigma]
      exact sum_targetAt_inducedMask_perm G sigma
    _ = (720 : ℚ) *
        (∑ x : Fin 6 → V,
          targetAt (inducedMask G x) identityOrder) := by
      rw [List.map_const', List.sum_replicate, sampleOrders_length,
        nsmul_eq_mul]
      norm_num
    _ = _ := by rw [sum_targetAt_inducedMask_identityOrder]

end

end Erdos128.C4Certificate
