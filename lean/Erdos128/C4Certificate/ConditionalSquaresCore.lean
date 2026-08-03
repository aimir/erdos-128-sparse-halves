import Erdos128.C4Certificate.TupleSums
import Erdos128.C4Certificate.Soundness

set_option linter.style.header false

/-!
# Per-order conditional-square factorization

For the identity order of the six sampled positions, each rank-one flag term
is a conditional square: the `s0` block has two independent triples, the `s2`
blocks have two common roots and two independent leaf pairs, and the `u4`
blocks have four common roots and two independent leaves.

This module deliberately contains no certificate data and no enumeration of
the 720 label orders.  The finite-order aggregation lives in
`ConditionalSquares`.
-/

namespace Erdos128.C4Certificate

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The flag value on one unrooted three-vertex half.  Repeated filler
coordinates are harmless because the `s0` feature reads only positions
`0,1,2`. -/
def s0HalfFeature (vector : List ℚ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b c : V) : ℚ :=
  feature ⟨.s0, 0, vector⟩
    (inducedMask G (sample6 a b c a b c)) identityOrder false

/-- The flag value on one two-root, two-leaf half. -/
def s2HalfFeature (rootEdge : Bool) (vector : List ℚ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r₀ r₁ a b : V) : ℚ :=
  feature ⟨.s2 rootEdge, 0, vector⟩
    (inducedMask G (sample6 r₀ r₁ a b a b)) identityOrder false

/-- The flag value on one four-root, one-leaf half. -/
def u4HalfFeature (root : Nat) (vector : List ℚ)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r₀ r₁ r₂ r₃ a : V) : ℚ :=
  feature ⟨.u4 root, 0, vector⟩
    (inducedMask G (sample6 r₀ r₁ r₂ r₃ a a)) identityOrder false

lemma feature_s0_sample6_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (weight : ℚ) (vector : List ℚ) (a b c d e f : V) :
    feature ⟨.s0, weight, vector⟩
        (inducedMask G (sample6 a b c d e f)) identityOrder false =
      s0HalfFeature vector G a b c := by
  simp [s0HalfFeature, feature, featureIndex, identityOrder, flag0Key, mask3,
    maskAdj_inducedMask]

lemma feature_s0_sample6_true (G : SimpleGraph V) [DecidableRel G.Adj]
    (weight : ℚ) (vector : List ℚ) (a b c d e f : V) :
    feature ⟨.s0, weight, vector⟩
        (inducedMask G (sample6 a b c d e f)) identityOrder true =
      s0HalfFeature vector G d e f := by
  simp [s0HalfFeature, feature, featureIndex, identityOrder, flag0Key, mask3,
    maskAdj_inducedMask]

lemma feature_s2_sample6_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (rootEdge : Bool) (weight : ℚ) (vector : List ℚ)
    (r₀ r₁ a b c d : V) :
    feature ⟨.s2 rootEdge, weight, vector⟩
        (inducedMask G (sample6 r₀ r₁ a b c d)) identityOrder false =
      s2HalfFeature rootEdge vector G r₀ r₁ a b := by
  simp [s2HalfFeature, feature, featureIndex, identityOrder, flag2Key, mask4,
    maskAdj_inducedMask, G.adj_comm] <;> congr 1

lemma feature_s2_sample6_true (G : SimpleGraph V) [DecidableRel G.Adj]
    (rootEdge : Bool) (weight : ℚ) (vector : List ℚ)
    (r₀ r₁ a b c d : V) :
    feature ⟨.s2 rootEdge, weight, vector⟩
        (inducedMask G (sample6 r₀ r₁ a b c d)) identityOrder true =
      s2HalfFeature rootEdge vector G r₀ r₁ c d := by
  simp [s2HalfFeature, feature, featureIndex, identityOrder, flag2Key, mask4,
    maskAdj_inducedMask, G.adj_comm] <;> congr 1

/-- The canonical root code only depends on the four sampled root values. -/
lemma canonicalRootCode_induced_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : Fin 6 → V)
    (hroots : ∀ i : Fin 4,
      x ((rootsOfPerm identityOrder) i) =
        y ((rootsOfPerm identityOrder) i)) :
    canonicalRootCode (inducedMask G x) (rootsOfPerm identityOrder) =
      canonicalRootCode (inducedMask G y) (rootsOfPerm identityOrder) := by
  unfold canonicalRootCode
  apply congrArg (fun l : List Nat => l.foldl min 65536)
  apply List.map_congr_left
  intro p hp
  have hrm :
      rootMask (inducedMask G x) (rootsOfPerm identityOrder) p =
        rootMask (inducedMask G y) (rootsOfPerm identityOrder) p := by
    unfold rootMask
    simp only [mask4, maskAdj_inducedMask]
    simp_rw [hroots]
  rw [hrm]

/-- Once the four roots and the selected leaf value agree, so does its
canonical leaf profile. -/
lemma canonicalLeafProfile_induced_eq
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : Fin 6 → V) (leafX leafY : Fin 6)
    (hroots : ∀ i : Fin 4,
      x ((rootsOfPerm identityOrder) i) =
        y ((rootsOfPerm identityOrder) i))
    (hleaf : x leafX = y leafY) :
    canonicalLeafProfile (inducedMask G x) (rootsOfPerm identityOrder) leafX =
      canonicalLeafProfile (inducedMask G y) (rootsOfPerm identityOrder) leafY := by
  have hcode := canonicalRootCode_induced_eq G x y hroots
  unfold canonicalLeafProfile
  rw [hcode]
  unfold leafProfileAtCode
  simp only [maskAdj_inducedMask]
  rw [hleaf]
  simp_rw [hroots]

lemma feature_u4_sample6_false (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : Nat) (weight : ℚ) (vector : List ℚ)
    (r₀ r₁ r₂ r₃ a b : V) :
    feature ⟨.u4 root, weight, vector⟩
        (inducedMask G (sample6 r₀ r₁ r₂ r₃ a b)) identityOrder false =
      u4HalfFeature root vector G r₀ r₁ r₂ r₃ a := by
  let x := sample6 r₀ r₁ r₂ r₃ a b
  let y := sample6 r₀ r₁ r₂ r₃ a a
  have hroots : ∀ i : Fin 4,
      x ((rootsOfPerm identityOrder) i) =
        y ((rootsOfPerm identityOrder) i) := by
    intro i
    fin_cases i <;> rfl
  have hcode := canonicalRootCode_induced_eq G x y hroots
  have hroot :
      canonicalRootMask (inducedMask G x) (rootsOfPerm identityOrder) =
        canonicalRootMask (inducedMask G y) (rootsOfPerm identityOrder) := by
    unfold canonicalRootMask
    rw [hcode]
  have hleaf := canonicalLeafProfile_induced_eq G x y 4 4 hroots (by rfl)
  unfold u4HalfFeature feature featureIndex
  simp only [identityOrder_apply, Bool.false_eq_true, if_false, if_true]
  rw [hroot, hleaf]

lemma feature_u4_sample6_true (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : Nat) (weight : ℚ) (vector : List ℚ)
    (r₀ r₁ r₂ r₃ a b : V) :
    feature ⟨.u4 root, weight, vector⟩
        (inducedMask G (sample6 r₀ r₁ r₂ r₃ a b)) identityOrder true =
      u4HalfFeature root vector G r₀ r₁ r₂ r₃ b := by
  let x := sample6 r₀ r₁ r₂ r₃ a b
  let y := sample6 r₀ r₁ r₂ r₃ b b
  have hroots : ∀ i : Fin 4,
      x ((rootsOfPerm identityOrder) i) =
        y ((rootsOfPerm identityOrder) i) := by
    intro i
    fin_cases i <;> rfl
  have hcode := canonicalRootCode_induced_eq G x y hroots
  have hroot :
      canonicalRootMask (inducedMask G x) (rootsOfPerm identityOrder) =
        canonicalRootMask (inducedMask G y) (rootsOfPerm identityOrder) := by
    unfold canonicalRootMask
    rw [hcode]
  have hleaf := canonicalLeafProfile_induced_eq G x y 5 4 hroots (by rfl)
  unfold u4HalfFeature feature featureIndex
  simp only [identityOrder_apply, Bool.false_eq_true, if_false, if_true]
  rw [hroot, hleaf]

/-- One positive rank-one term has a nonnegative global with-replacement
average at the identity order. -/
theorem sum_termAt_identityOrder_nonneg
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : RankOneTerm)
    (hweight : 0 ≤ t.weight) :
    0 ≤ ∑ x : Fin 6 → V,
      termAt t (inducedMask G x) identityOrder := by
  rcases t with ⟨block, weight, vector⟩
  cases block with
  | s0 =>
      rw [sum_sample6]
      simp_rw [termAt, feature_s0_sample6_false,
        feature_s0_sample6_true]
      rw [sum_six_unrooted_square]
      exact mul_nonneg hweight (sq_nonneg _)
  | s2 rootEdge =>
      rw [sum_sample6]
      simp_rw [termAt, feature_s2_sample6_false,
        feature_s2_sample6_true]
      rw [sum_six_two_root_square]
      apply Finset.sum_nonneg
      intro r₀ hr₀
      apply Finset.sum_nonneg
      intro r₁ hr₁
      exact mul_nonneg hweight (sq_nonneg _)
  | u4 root =>
      rw [sum_sample6]
      simp_rw [termAt, feature_u4_sample6_false,
        feature_u4_sample6_true]
      rw [sum_six_four_root_square]
      apply Finset.sum_nonneg
      intro r₀ hr₀
      apply Finset.sum_nonneg
      intro r₁ hr₁
      apply Finset.sum_nonneg
      intro r₂ hr₂
      apply Finset.sum_nonneg
      intro r₃ hr₃
      exact mul_nonneg hweight (sq_nonneg _)

end

end Erdos128.C4Certificate
