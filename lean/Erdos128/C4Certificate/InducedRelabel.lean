import Erdos128.C4Certificate.PointwiseRelabel
import Erdos128.C4Certificate.InducedMaskBasics

set_option linter.style.header false

/-!
# Relabelling with-replacement six-tuples

These lightweight identities are the reindexing part of the global averaging
argument.  They separate the orbit-classification proof from the subsequent
sum-of-squares factorization.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Relabelling the six positions of a sampled tuple relabels its induced
row-major adjacency mask in the same way. -/
theorem inducedMask_comp_perm (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) (sigma : Equiv.Perm (Fin 6)) :
    inducedMask G (x ∘ sigma) =
      pointwiseRelabelMask (inducedMask G x) sigma := by
  funext e
  change decide (G.Adj (x (sigma (edgeEnds e).1))
      (x (sigma (edgeEnds e).2))) =
    maskAdj (inducedMask G x) (sigma (edgeEnds e).1)
      (sigma (edgeEnds e).2)
  exact (maskAdj_inducedMask_basic G x _ _).symm

/-- The identity order, kept as a named function for the conditional-square
factorization. -/
def identityOrder : Fin 6 → Fin 6 := fun i ↦ i

@[simp]
theorem identityOrder_apply (i : Fin 6) : identityOrder i = i := rfl

theorem termAt_inducedMask_perm (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : RankOneTerm) (x : Fin 6 → V) (sigma : Equiv.Perm (Fin 6)) :
    termAt t (inducedMask G x) sigma =
      termAt t (inducedMask G (x ∘ sigma)) identityOrder := by
  calc
    termAt t (inducedMask G x) sigma =
        termAt t (inducedMask G x) (sigma ∘ identityOrder) := by
      rfl
    _ = termAt t
        (pointwiseRelabelMask (inducedMask G x) sigma) identityOrder :=
      (termAt_pointwiseRelabelMask t (inducedMask G x) sigma identityOrder).symm
    _ = termAt t (inducedMask G (x ∘ sigma)) identityOrder := by
      rw [inducedMask_comp_perm]

/-- For each order, summing a term over all six-tuples is the same as summing
it at the identity order. -/
theorem sum_termAt_inducedMask_perm (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : RankOneTerm) (sigma : Equiv.Perm (Fin 6)) :
    (∑ x : Fin 6 → V, termAt t (inducedMask G x) sigma) =
      ∑ x : Fin 6 → V, termAt t (inducedMask G x) identityOrder := by
  let reindex : (Fin 6 → V) ≃ (Fin 6 → V) :=
    Equiv.arrowCongr sigma.symm (Equiv.refl V)
  have hreindex (x : Fin 6 → V) : reindex x = x ∘ sigma := by
    funext i
    rfl
  calc
    (∑ x : Fin 6 → V, termAt t (inducedMask G x) sigma) =
        ∑ x : Fin 6 → V,
          termAt t (inducedMask G (x ∘ sigma)) identityOrder := by
      apply Finset.sum_congr rfl
      intro x hx
      exact termAt_inducedMask_perm G t x sigma
    _ = ∑ x : Fin 6 → V,
          termAt t (inducedMask G (reindex x)) identityOrder := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hreindex]
    _ = ∑ x : Fin 6 → V,
          termAt t (inducedMask G x) identityOrder := by
      exact reindex.sum_comp
        (fun x : Fin 6 → V ↦ termAt t (inducedMask G x) identityOrder)

end

end Erdos128.C4Certificate
