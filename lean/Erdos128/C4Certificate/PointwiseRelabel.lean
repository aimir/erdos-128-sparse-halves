import Erdos128.C4Certificate.Defs

set_option linter.style.header false

/-!
# Lightweight pointwise relabelling for the C4 certificate

This module deliberately imports only the lightweight semantic definitions.  It
contains the pointwise identities needed to reindex sampled six-tuples,
without importing the finite-host classifier or the Lehmer-rank proof used by
the full orbit-classification API in `Relabel`.
-/

namespace Erdos128.C4Certificate

/-- Relabel a row-major C4 mask by a permutation of its six positions. -/
def pointwiseRelabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6)) : Mask :=
  fun e ↦ maskAdj m (sigma (edgeEnds e).1) (sigma (edgeEnds e).2)

@[simp]
theorem pointwiseMaskAdj_self (m : Mask) (i : Fin 6) :
    maskAdj m i i = false := by
  fin_cases i <;> rfl

theorem pointwiseMaskAdj_comm (m : Mask) (i j : Fin 6) :
    maskAdj m i j = maskAdj m j i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem maskAdj_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    maskAdj (pointwiseRelabelMask m sigma) i j =
      maskAdj m (sigma i) (sigma j) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (pointwiseMaskAdj_self m _).symm
    | exact pointwiseMaskAdj_comm m _ _

@[simp]
theorem maskAdjQ_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    maskAdjQ (pointwiseRelabelMask m sigma) i j =
      maskAdjQ m (sigma i) (sigma j) := by
  simp [maskAdjQ]

/-- Pointwise target invariance; no averaging over `allOrders` is used. -/
theorem targetAt_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (p : Fin 6 → Fin 6) :
    targetAt (pointwiseRelabelMask m sigma) p =
      targetAt m (sigma ∘ p) := by
  simp [targetAt, Function.comp_def]

private theorem mask3_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (a b c : Fin 6) :
    mask3 (pointwiseRelabelMask m sigma) a b c =
      mask3 m (sigma a) (sigma b) (sigma c) := by
  simp [mask3]

private theorem flag0Key_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (a b c : Fin 6) :
    flag0Key (pointwiseRelabelMask m sigma) a b c =
      flag0Key m (sigma a) (sigma b) (sigma c) := by
  simp [flag0Key, mask3_pointwiseRelabelMask]

private theorem mask4_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r₀ r₁ a b : Fin 6) :
    mask4 (pointwiseRelabelMask m sigma) r₀ r₁ a b =
      mask4 m (sigma r₀) (sigma r₁) (sigma a) (sigma b) := by
  simp [mask4]

private theorem flag2Key_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r₀ r₁ a b : Fin 6) :
    flag2Key (pointwiseRelabelMask m sigma) r₀ r₁ a b =
      flag2Key m (sigma r₀) (sigma r₁) (sigma a) (sigma b) := by
  simp [flag2Key, mask4_pointwiseRelabelMask]

private theorem rootMask_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 → Fin 6)
    (p : Fin 4 → Fin 4) :
    rootMask (pointwiseRelabelMask m sigma) r p =
      rootMask m (sigma ∘ r) p := by
  simp [rootMask, mask4_pointwiseRelabelMask, Function.comp_apply]

private theorem canonicalRootCode_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 → Fin 6) :
    canonicalRootCode (pointwiseRelabelMask m sigma) r =
      canonicalRootCode m (sigma ∘ r) := by
  simp [canonicalRootCode, rootMask_pointwiseRelabelMask]

private theorem canonicalRootMask_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 → Fin 6) :
    canonicalRootMask (pointwiseRelabelMask m sigma) r =
      canonicalRootMask m (sigma ∘ r) := by
  simp [canonicalRootMask, canonicalRootCode_pointwiseRelabelMask]

private theorem leafProfileAtCode_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 → Fin 6) (leaf : Fin 6)
    (code : Nat) :
    leafProfileAtCode (pointwiseRelabelMask m sigma) r leaf code =
      leafProfileAtCode m (sigma ∘ r) (sigma leaf) code := by
  unfold leafProfileAtCode
  simp only [maskAdj_pointwiseRelabelMask, Function.comp_apply]
  ring

private theorem canonicalLeafProfile_pointwiseRelabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 → Fin 6) (leaf : Fin 6) :
    canonicalLeafProfile (pointwiseRelabelMask m sigma) r leaf =
      canonicalLeafProfile m (sigma ∘ r) (sigma leaf) := by
  simp [canonicalLeafProfile, canonicalRootCode_pointwiseRelabelMask,
    leafProfileAtCode_pointwiseRelabelMask]

private theorem rootsOfPerm_pointwiseComp (sigma : Equiv.Perm (Fin 6))
    (p : Fin 6 → Fin 6) :
    rootsOfPerm (sigma ∘ p) = sigma ∘ rootsOfPerm p := by
  rfl

theorem featureIndex_pointwiseRelabelMask (block : Block) (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (p : Fin 6 → Fin 6) (right : Bool) :
    featureIndex block (pointwiseRelabelMask m sigma) p right =
      featureIndex block m (sigma ∘ p) right := by
  cases block with
  | s0 =>
      simp [featureIndex, flag0Key_pointwiseRelabelMask, Function.comp_def]
  | s2 rootEdge =>
      simp [featureIndex, flag2Key_pointwiseRelabelMask, Function.comp_def]
  | u4 root =>
      simp only [featureIndex, canonicalRootMask_pointwiseRelabelMask,
        canonicalLeafProfile_pointwiseRelabelMask]
      rw [rootsOfPerm_pointwiseComp]
      cases right <;> rfl

/-- Pointwise rank-one-term invariance; no order enumeration is imported. -/
theorem termAt_pointwiseRelabelMask (t : RankOneTerm) (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (p : Fin 6 → Fin 6) :
    termAt t (pointwiseRelabelMask m sigma) p =
      termAt t m (sigma ∘ p) := by
  simp [termAt, feature, featureIndex_pointwiseRelabelMask]

end Erdos128.C4Certificate
