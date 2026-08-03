import Erdos128.C4Certificate.ConditionalSquaresCore
import Erdos128.C4Certificate.Data
import Erdos128.C4Certificate.OrderFactsLight

set_option linter.style.header false

/-!
# Global nonnegativity of the C4 sum-of-squares side

The per-order conditional-square argument is isolated in
`ConditionalSquaresCore`.  This compatibility module loads the literal
certificate terms and the checked 720-order enumeration only for the final
aggregation theorem.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

lemma fintype_sum_list_sum {P : Type*} (l : List P)
    (F : (Fin 6 → V) → P → ℚ) :
    (∑ x : Fin 6 → V, (l.map (F x)).sum) =
      (l.map fun p => ∑ x : Fin 6 → V, F x p).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The complete SOS coefficient has nonnegative total mass over all
with-replacement six-tuples. -/
theorem sum_sosCoefficient_inducedMask_nonneg
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ ∑ x : Fin 6 → V, sosCoefficient (inducedMask G x) := by
  have hreindex :
      (∑ x : Fin 6 → V, sosCoefficient (inducedMask G x)) =
        (720 : ℚ) *
          (certificateTerms.map fun t =>
            ∑ x : Fin 6 → V,
              termAt t (inducedMask G x) identityOrder).sum := by
    unfold sosCoefficient
    rw [fintype_sum_list_sum]
    calc
      (allOrders.map fun p =>
          ∑ x : Fin 6 → V,
            (certificateTerms.map fun t =>
              termAt t (inducedMask G x) p).sum).sum =
          (allOrders.map fun _ =>
            (certificateTerms.map fun t =>
              ∑ x : Fin 6 → V,
                termAt t (inducedMask G x) identityOrder).sum).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro p hp
        rw [fintype_sum_list_sum]
        let sigma : Equiv.Perm (Fin 6) :=
          Equiv.ofBijective p (sampleOrders_bijective p hp)
        have hsigma : (sigma : Fin 6 → Fin 6) = p := rfl
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        rw [← hsigma]
        exact sum_termAt_inducedMask_perm G t sigma
      _ = _ := by
        rw [List.map_const', List.sum_replicate, sampleOrders_length,
          nsmul_eq_mul]
        norm_num
  rw [hreindex]
  apply mul_nonneg (by norm_num)
  apply List.sum_nonneg
  intro z hz
  simp only [List.mem_map] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  exact sum_termAt_identityOrder_nonneg G t
    (certificateTerms_weight_pos t ht).le

end

end Erdos128.C4Certificate
