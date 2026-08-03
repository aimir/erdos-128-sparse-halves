import Erdos128.C4Certificate.Data
import Erdos128.C4Certificate.OrderFactsLight
import Erdos128.C4Certificate.RelabelRank
import Erdos128.FiniteHostClassification

set_option linter.style.header false

/-!
# Relabelling invariance of the finite C4 certificate

Both sides of the six-vertex certificate are averaged over every ordering of
the six labels.  Consequently they depend only on the isomorphism class of the
labelled host.  This file proves that fact symbolically; no host certificate is
evaluated here.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

/-- Relabel a row-major C4 mask by a permutation of its six vertex labels. -/
def relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6)) : Mask :=
  fun e => maskAdj m (sigma (edgeEnds e).1) (sigma (edgeEnds e).2)

@[simp]
theorem maskAdj_self (m : Mask) (i : Fin 6) : maskAdj m i i = false := by
  fin_cases i <;> rfl

theorem maskAdj_comm (m : Mask) (i j : Fin 6) :
    maskAdj m i j = maskAdj m j i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem maskAdj_relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6))
    (i j : Fin 6) :
    maskAdj (relabelMask m sigma) i j = maskAdj m (sigma i) (sigma j) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (maskAdj_self m _).symm
    | exact maskAdj_comm m _ _

@[simp]
theorem maskAdjQ_relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6))
    (i j : Fin 6) :
    maskAdjQ (relabelMask m sigma) i j = maskAdjQ m (sigma i) (sigma j) := by
  simp [maskAdjQ]

/-- The literal list `allOrders` has no repeated functions. -/
theorem allOrders_nodup : allOrders.Nodup := by
  exact allOrders_nodup_via_Lehmer

/-- Every function in the literal list `allOrders` is a permutation. -/
theorem allOrders_bijective (p : Fin 6 -> Fin 6) (hp : p ∈ allOrders) :
    Function.Bijective p :=
  sampleOrders_bijective p hp

theorem allOrders_length : allOrders.length = 720 := by
  exact sampleOrders_length

/-- There are exactly 720 bijections from `Fin 6` to itself. -/
theorem card_bijective_endofunctions_fin6 :
    Fintype.card {p : Fin 6 -> Fin 6 // Function.Bijective p} = 720 := by
  rw [Fintype.card_congr Equiv.bijectiveEquiv, Fintype.card_perm]
  norm_num

/-- The literal 720-element order list contains every bijection of `Fin 6`.
The proof uses its checked `Nodup`, bijectivity, and cardinality, rather than a
large search for an element in the literal list. -/
theorem mem_allOrders_of_bijective (p : Fin 6 -> Fin 6)
    (hp : Function.Bijective p) : p ∈ allOrders := by
  let orders : Finset (Fin 6 -> Fin 6) := allOrders.toFinset
  let bijections : Finset (Fin 6 -> Fin 6) :=
    Finset.univ.filter Function.Bijective
  have hsubset : orders ⊆ bijections := by
    intro q hq
    have hq' : q ∈ allOrders := by simpa [orders] using hq
    change q ∈ Finset.univ.filter Function.Bijective
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ q, allOrders_bijective q hq'⟩
  have horders : orders.card = 720 := by
    dsimp [orders]
    rw [List.toFinset_card_of_nodup allOrders_nodup, allOrders_length]
  have hbijections : bijections.card = 720 := by
    rw [show bijections.card =
        Fintype.card {q : Fin 6 -> Fin 6 // Function.Bijective q} by
      simp [bijections, Fintype.card_subtype]]
    exact card_bijective_endofunctions_fin6
  have heq : orders = bijections :=
    Finset.eq_of_subset_of_card_le hsubset (by omega)
  have : p ∈ bijections := by
    change p ∈ Finset.univ.filter Function.Bijective
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ p, hp⟩
  have : p ∈ orders := by simpa [heq] using this
  simpa [orders] using this

theorem mem_allOrders_iff_bijective (p : Fin 6 -> Fin 6) :
    p ∈ allOrders <-> Function.Bijective p :=
  ⟨allOrders_bijective p, mem_allOrders_of_bijective p⟩

/-- Left composition by a permutation permutes the literal list of orders. -/
theorem allOrders_map_comp_perm (sigma : Equiv.Perm (Fin 6)) :
    (allOrders.map fun p => sigma ∘ p).Perm allOrders := by
  have hforward : (allOrders.map fun p => sigma ∘ p) ⊆ allOrders := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact mem_allOrders_of_bijective _
      (sigma.bijective.comp (allOrders_bijective q hq))
  have hbackward : allOrders ⊆ (allOrders.map fun p => sigma ∘ p) := by
    intro p hp
    apply List.mem_map.mpr
    refine ⟨sigma.symm ∘ p,
      mem_allOrders_of_bijective _
        (sigma.symm.bijective.comp (allOrders_bijective p hp)), ?_⟩
    funext i
    simp
  exact
    ((allOrders_nodup.map sigma.injective.comp_left).subperm hforward).antisymm
      (allOrders_nodup.subperm hbackward)

theorem sum_allOrders_comp_perm (sigma : Equiv.Perm (Fin 6))
    (f : (Fin 6 -> Fin 6) -> ℚ) :
    (allOrders.map fun p => f (sigma ∘ p)).sum =
      (allOrders.map f).sum := by
  have hperm := (allOrders_map_comp_perm sigma).map f
  simpa [List.map_map, Function.comp_def] using hperm.sum_eq

theorem targetAt_relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6))
    (p : Fin 6 -> Fin 6) :
    targetAt (relabelMask m sigma) p = targetAt m (sigma ∘ p) := by
  simp [targetAt, Function.comp_def]

theorem targetCoefficient_relabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) :
    targetCoefficient (relabelMask m sigma) = targetCoefficient m := by
  unfold targetCoefficient
  calc
    (allOrders.map (targetAt (relabelMask m sigma))).sum =
        (allOrders.map fun p => targetAt m (sigma ∘ p)).sum := by
      congr 1
      apply List.map_congr_left
      intro p _
      exact targetAt_relabelMask m sigma p
    _ = (allOrders.map (targetAt m)).sum :=
      sum_allOrders_comp_perm sigma (targetAt m)

private theorem mask3_relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6))
    (a b c : Fin 6) :
    mask3 (relabelMask m sigma) a b c = mask3 m (sigma a) (sigma b) (sigma c) := by
  simp [mask3]

private theorem flag0Key_relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6))
    (a b c : Fin 6) :
    flag0Key (relabelMask m sigma) a b c =
      flag0Key m (sigma a) (sigma b) (sigma c) := by
  simp [flag0Key, mask3_relabelMask]

private theorem mask4_relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6))
    (r0 r1 a b : Fin 6) :
    mask4 (relabelMask m sigma) r0 r1 a b =
      mask4 m (sigma r0) (sigma r1) (sigma a) (sigma b) := by
  simp [mask4]

private theorem flag2Key_relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6))
    (r0 r1 a b : Fin 6) :
    flag2Key (relabelMask m sigma) r0 r1 a b =
      flag2Key m (sigma r0) (sigma r1) (sigma a) (sigma b) := by
  simp [flag2Key, mask4_relabelMask]

private theorem rootMask_relabelMask (m : Mask) (sigma : Equiv.Perm (Fin 6))
    (r : Fin 4 -> Fin 6) (p : Fin 4 -> Fin 4) :
    rootMask (relabelMask m sigma) r p = rootMask m (sigma ∘ r) p := by
  simp [rootMask, mask4_relabelMask, Function.comp_apply]

private theorem canonicalRootCode_relabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 -> Fin 6) :
    canonicalRootCode (relabelMask m sigma) r =
      canonicalRootCode m (sigma ∘ r) := by
  simp [canonicalRootCode, rootMask_relabelMask]

private theorem canonicalRootMask_relabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 -> Fin 6) :
    canonicalRootMask (relabelMask m sigma) r =
      canonicalRootMask m (sigma ∘ r) := by
  simp [canonicalRootMask, canonicalRootCode_relabelMask]

private theorem leafProfileAtCode_relabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 -> Fin 6) (leaf : Fin 6)
    (code : Nat) :
    leafProfileAtCode (relabelMask m sigma) r leaf code =
      leafProfileAtCode m (sigma ∘ r) (sigma leaf) code := by
  unfold leafProfileAtCode
  simp only [maskAdj_relabelMask, Function.comp_apply]
  ring

private theorem canonicalLeafProfile_relabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (r : Fin 4 -> Fin 6) (leaf : Fin 6) :
    canonicalLeafProfile (relabelMask m sigma) r leaf =
      canonicalLeafProfile m (sigma ∘ r) (sigma leaf) := by
  simp [canonicalLeafProfile, canonicalRootCode_relabelMask,
    leafProfileAtCode_relabelMask]

private theorem rootsOfPerm_comp (sigma : Equiv.Perm (Fin 6))
    (p : Fin 6 -> Fin 6) :
    rootsOfPerm (sigma ∘ p) = sigma ∘ rootsOfPerm p := by
  rfl

theorem featureIndex_relabelMask (block : Block) (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (p : Fin 6 -> Fin 6) (right : Bool) :
    featureIndex block (relabelMask m sigma) p right =
      featureIndex block m (sigma ∘ p) right := by
  cases block with
  | s0 =>
      simp [featureIndex, flag0Key_relabelMask, Function.comp_def]
  | s2 rootEdge =>
      simp [featureIndex, flag2Key_relabelMask, Function.comp_def]
  | u4 root =>
      simp only [featureIndex, canonicalRootMask_relabelMask,
        canonicalLeafProfile_relabelMask]
      rw [rootsOfPerm_comp]
      cases right <;> rfl

theorem termAt_relabelMask (t : RankOneTerm) (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) (p : Fin 6 -> Fin 6) :
    termAt t (relabelMask m sigma) p = termAt t m (sigma ∘ p) := by
  simp [termAt, feature, featureIndex_relabelMask]

theorem sosCoefficient_relabelMask (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) :
    sosCoefficient (relabelMask m sigma) = sosCoefficient m := by
  unfold sosCoefficient
  simp_rw [termAt_relabelMask]
  exact sum_allOrders_comp_perm sigma
    (fun p => (certificateTerms.map fun t => termAt t m p).sum)

/-- Interpret the row-major mask as the symmetric adjacency mask expected by
the generic finite-host classifier. -/
def toClassificationMask (m : Mask) :
    FiniteHostClassification.AdjMask 6 := maskAdj m

theorem toClassificationMask_isSimple (m : Mask) :
    FiniteHostClassification.IsSimpleMask (toClassificationMask m) := by
  exact ⟨maskAdj_self m, maskAdj_comm m⟩

theorem toClassificationMask_isTriangleFree {m : Mask}
    (htriangle : IsTriangleFreeMask m) :
    FiniteHostClassification.IsTriangleFreeMask (toClassificationMask m) :=
  htriangle

theorem toClassificationMask_relabel (m : Mask)
    (sigma : Equiv.Perm (Fin 6)) :
    FiniteHostClassification.relabelMask (toClassificationMask m) sigma =
      toClassificationMask (relabelMask m sigma) := by
  funext i j
  simp [FiniteHostClassification.relabelMask, toClassificationMask]

end Erdos128.C4Certificate
