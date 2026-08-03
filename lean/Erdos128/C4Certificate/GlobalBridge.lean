import Erdos128.C4Certificate.ConditionalSquares
import Erdos128.C4Certificate.TargetAveraging
import Erdos128.IntegratedBound

set_option linter.style.header false

/-!
# From the finite six-vertex certificate to the graph theorem

This is the final symbolic averaging bridge.  Its only certificate hypothesis
is the checked inequality on every triangle-free labelled mask on `Fin 6`.
No host table or finite-classification data is imported here.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

noncomputable section

universe u

/-- A pointwise certificate on all triangle-free six-vertex masks implies the
denominator-cleared C4 inequality for every finite triangle-free graph. -/
theorem c4FlagCertificate_of_mask_bound
    (hmask : ∀ m : Mask, IsTriangleFreeMask m →
      sosCoefficient m ≤ targetCoefficient m)
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) :
    C4FlagCertificate G := by
  have hpointwise : ∀ x : Fin 6 → V,
      sosCoefficient (inducedMask G x) ≤
        targetCoefficient (inducedMask G x) := by
    intro x
    exact hmask (inducedMask G x) (inducedMask_isTriangleFree G htri x)
  have hsum :
      (∑ x : Fin 6 → V, sosCoefficient (inducedMask G x)) ≤
        ∑ x : Fin 6 → V, targetCoefficient (inducedMask G x) := by
    exact Finset.sum_le_sum fun x hx => hpointwise x
  have htarget_nonneg :
      0 ≤ ∑ x : Fin 6 → V,
        targetCoefficient (inducedMask G x) :=
    (sum_sosCoefficient_inducedMask_nonneg G).trans hsum
  rw [sum_targetCoefficient_inducedMask] at htarget_nonneg
  have hpoly :
      0 ≤ (Fintype.card V : ℚ) ^ 2 * c4Hom G -
        8 * (G.edgeFinset.card : ℚ) ^ 3 +
        2 * c4FlagGamma * (G.edgeFinset.card : ℚ) *
          (Fintype.card V : ℚ) ^ 4 := by
    nlinarith
  unfold C4FlagCertificate
  linarith

/-- Provider constructor at exactly the interface used by the integrated
`131/5000` proof. -/
theorem c4FlagCertificateProvider_of_mask_bound
    (hmask : ∀ m : Mask, IsTriangleFreeMask m →
      sosCoefficient m ≤ targetCoefficient m) :
    C4FlagCertificateProvider := by
  intro V instFintype instDecidableEq G instAdj htri
  exact c4FlagCertificate_of_mask_bound hmask G htri

end

end Erdos128.C4Certificate
