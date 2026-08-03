import Erdos128.ExternalInputs
import Erdos128.GraphCasts
import Erdos128.GraphRational
import Erdos128.SimpleBound

set_option linter.style.header false

/-!
# Constructive high-density profiles

This module formalizes the elementary maximum-degree branch first.  The
edge-anchor branch is developed below it and will be combined with the exact
`C4` certificate.
-/

namespace Erdos128

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u} [Fintype V]

/-- The constant-mass profile on the neighbourhood of `v` whose total mass is
half the order of the graph. -/
def neighborhoodHalfProfile
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : V → ℚ :=
  fun w ↦ if G.Adj v w then
    (Fintype.card V : ℚ) / (2 * (G.degree v : ℚ))
  else 0

/-- In a triangle-free graph, a neighbourhood containing at least half the
vertices supports a fractional half of zero edge cost. -/
theorem exists_zeroCost_half_of_largeDegree
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) {v : V}
    (hv : Fintype.card V ≤ 2 * G.degree v) :
    ∃ x : V → ℚ, IsFractionalHalf x ∧ edgeCost G x = 0 := by
  classical
  have hnNat : 0 < Fintype.card V := Fintype.card_pos
  have hdNat : 0 < G.degree v := by omega
  have hn : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hnNat
  have hd : (0 : ℚ) < (G.degree v : ℚ) := by exact_mod_cast hdNat
  have hvQ : (Fintype.card V : ℚ) ≤ 2 * (G.degree v : ℚ) := by
    exact_mod_cast hv
  let q : ℚ := (Fintype.card V : ℚ) / (2 * (G.degree v : ℚ))
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one (by positivity : (0 : ℚ) < 2 * (G.degree v : ℚ))]
    exact hvQ
  refine ⟨neighborhoodHalfProfile G v, ?_, ?_⟩
  · constructor
    · intro w
      by_cases hw : G.Adj v w
      · simpa [neighborhoodHalfProfile, hw, q] using And.intro hq0 hq1
      · simp [neighborhoodHalfProfile, hw]
    · calc
        (∑ w, neighborhoodHalfProfile G v w) =
            (G.degree v : ℚ) * q := by
              simp [neighborhoodHalfProfile, q,
                ← SimpleGraph.mem_neighborFinset]
        _ = (Fintype.card V : ℚ) / 2 := by
          dsimp [q]
          field_simp
  · apply edgeCost_eq_zero_of_support_subset_indep G
      (G.isIndepSet_neighborSet_of_triangleFree htri v)
    intro w hw
    by_contra hnot
    have hadj : ¬G.Adj v w := hnot
    simp [neighborhoodHalfProfile, hadj] at hw

/-! ## The two profiles anchored at an edge -/

/-- The first independent neighbourhood in the edge-anchor construction. -/
def anchorA (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  G.neighborFinset u

/-- The second independent neighbourhood in the edge-anchor construction. -/
def anchorC (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  G.neighborFinset v

/-- Vertices outside the two anchored neighbourhoods. -/
def anchorB (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u v : V) : Finset V :=
  (anchorA G u ∪ anchorC G v)ᶜ

/-- The interpolation parameter for the two anchored fractional halves. -/
def anchorP (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℚ :=
  ((Fintype.card V : ℚ) / 2 - (G.degree u : ℚ)) /
    ((Fintype.card V : ℚ) - (G.degree u : ℚ) - (G.degree v : ℚ))

/-- The fractional half equal to one on `N(u)`, `p` outside both
neighbourhoods, and zero on `N(v)`. -/
def anchorLeftProfile (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) : V → ℚ :=
  fun w ↦ finsetIndicator (anchorA G u) w +
    anchorP G u v * finsetIndicator (anchorB G u v) w

/-- The symmetric anchored fractional half based at `N(v)`. -/
def anchorRightProfile (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) : V → ℚ :=
  fun w ↦ finsetIndicator (anchorC G v) w +
    (1 - anchorP G u v) * finsetIndicator (anchorB G u v) w

theorem anchorA_disjoint_anchorC
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    Disjoint (anchorA G u) (anchorC G v) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have huw : G.Adj u w := by
    simpa [anchorA] using (G.mem_neighborFinset u w).mp hwu
  have hvw : G.Adj v w := by
    simpa [anchorC] using (G.mem_neighborFinset v w).mp hwv
  have hI := G.isIndepSet_neighborSet_of_triangleFree htri v
  exact (hI huv.symm hvw huw.ne) huw

theorem card_anchorB
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (anchorB G u v).card =
      Fintype.card V - G.degree u - G.degree v := by
  have hdisj := anchorA_disjoint_anchorC G htri huv
  have hunion : (anchorA G u ∪ anchorC G v).card =
      G.degree u + G.degree v := by
    rw [Finset.card_union_of_disjoint hdisj]
    simp [anchorA, anchorC, SimpleGraph.card_neighborFinset_eq_degree]
  simp only [anchorB, Finset.card_compl, hunion]
  omega

theorem anchorP_mem_Icc
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsmall : ∀ w, 2 * G.degree w < Fintype.card V)
    (u v : V) :
    0 ≤ anchorP G u v ∧ anchorP G u v ≤ 1 := by
  have huNat := hsmall u
  have hvNat := hsmall v
  have hsumNat : G.degree u + G.degree v < Fintype.card V := by omega
  have hu : (2 : ℚ) * (G.degree u : ℚ) < Fintype.card V := by
    exact_mod_cast huNat
  have hv : (2 : ℚ) * (G.degree v : ℚ) < Fintype.card V := by
    exact_mod_cast hvNat
  have hsum : (G.degree u : ℚ) + G.degree v < Fintype.card V := by
    exact_mod_cast hsumNat
  have hz : (0 : ℚ) <
      (Fintype.card V : ℚ) - G.degree u - G.degree v := by linarith
  constructor
  · unfold anchorP
    exact div_nonneg (by linarith) hz.le
  · unfold anchorP
    rw [div_le_one hz]
    linarith

theorem isFractionalHalf_anchorLeftProfile
    [Nonempty V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hsmall : ∀ w, 2 * G.degree w < Fintype.card V)
    {u v : V} (huv : G.Adj u v) :
    IsFractionalHalf (anchorLeftProfile G u v) := by
  classical
  obtain ⟨hp0, hp1⟩ := anchorP_mem_Icc G hsmall u v
  constructor
  · intro w
    by_cases hA : w ∈ anchorA G u
    · have hB : w ∉ anchorB G u v := by
        simp [anchorB, hA]
      simp [anchorLeftProfile, finsetIndicator, hA, hB]
    · by_cases hB : w ∈ anchorB G u v
      · simpa [anchorLeftProfile, finsetIndicator, hA, hB] using
          And.intro hp0 hp1
      · simp [anchorLeftProfile, finsetIndicator, hA, hB]
  · have hcardB := card_anchorB G htri huv
    have hsumNat : G.degree u + G.degree v < Fintype.card V := by
      have hu := hsmall u
      have hv := hsmall v
      omega
    have hpartitionNat : (anchorB G u v).card + G.degree u + G.degree v =
        Fintype.card V := by rw [hcardB]; omega
    have hpartitionQ : ((anchorB G u v).card : ℚ) + G.degree u + G.degree v =
        Fintype.card V := by exact_mod_cast hpartitionNat
    have hcardBQ : ((anchorB G u v).card : ℚ) =
        (Fintype.card V : ℚ) - G.degree u - G.degree v := by linarith
    have hz : (0 : ℚ) <
        (Fintype.card V : ℚ) - G.degree u - G.degree v := by
      have hsumQ : (G.degree u : ℚ) + G.degree v < Fintype.card V := by
        exact_mod_cast hsumNat
      linarith
    rw [show (∑ w, anchorLeftProfile G u v w) =
        (G.degree u : ℚ) + anchorP G u v * (anchorB G u v).card by
      simp [anchorLeftProfile, Finset.sum_add_distrib, sum_finsetIndicator,
        anchorA, SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.mul_sum]]
    rw [hcardBQ]
    unfold anchorP
    field_simp
    ring

theorem isFractionalHalf_anchorRightProfile
    [Nonempty V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hsmall : ∀ w, 2 * G.degree w < Fintype.card V)
    {u v : V} (huv : G.Adj u v) :
    IsFractionalHalf (anchorRightProfile G u v) := by
  classical
  obtain ⟨hp0, hp1⟩ := anchorP_mem_Icc G hsmall u v
  have hq0 : 0 ≤ 1 - anchorP G u v := by linarith
  have hq1 : 1 - anchorP G u v ≤ 1 := by linarith
  constructor
  · intro w
    by_cases hC : w ∈ anchorC G v
    · have hB : w ∉ anchorB G u v := by
        simp [anchorB, hC]
      simp [anchorRightProfile, finsetIndicator, hC, hB]
    · by_cases hB : w ∈ anchorB G u v
      · simpa [anchorRightProfile, finsetIndicator, hC, hB] using
          And.intro hq0 hq1
      · simp [anchorRightProfile, finsetIndicator, hC, hB]
  · have hcardB := card_anchorB G htri huv
    have hsumNat : G.degree u + G.degree v < Fintype.card V := by
      have hu := hsmall u
      have hv := hsmall v
      omega
    have hpartitionNat : (anchorB G u v).card + G.degree u + G.degree v =
        Fintype.card V := by rw [hcardB]; omega
    have hpartitionQ : ((anchorB G u v).card : ℚ) + G.degree u + G.degree v =
        Fintype.card V := by exact_mod_cast hpartitionNat
    have hcardBQ : ((anchorB G u v).card : ℚ) =
        (Fintype.card V : ℚ) - G.degree u - G.degree v := by linarith
    rw [show (∑ w, anchorRightProfile G u v w) =
        (G.degree v : ℚ) + (1 - anchorP G u v) * (anchorB G u v).card by
      simp [anchorRightProfile, Finset.sum_add_distrib, sum_finsetIndicator,
        anchorC, SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.mul_sum]]
    rw [hcardBQ]
    unfold anchorP
    have hz : (0 : ℚ) <
        (Fintype.card V : ℚ) - G.degree u - G.degree v := by
      have hsumQ : (G.degree u : ℚ) + G.degree v < Fintype.card V := by
        exact_mod_cast hsumNat
      linarith
    field_simp
    ring

/-- Twice the bilinear mass between the two anchored neighbourhoods.  For
indicators this is exactly the number of edges between them. -/
def anchorCrossQ (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) : ℚ :=
  2 * edgeBilin G (finsetIndicator (anchorA G u))
    (finsetIndicator (anchorC G v))

private lemma edgeCost_anchorA_eq_zero
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (u : V) :
    edgeCost G (finsetIndicator (anchorA G u)) = 0 := by
  classical
  apply edgeCost_eq_zero_of_support_subset_indep G
    (G.isIndepSet_neighborSet_of_triangleFree htri u)
  intro w hw
  by_contra hnot
  have hadj : ¬G.Adj u w := hnot
  simp [finsetIndicator, anchorA, hadj] at hw

private lemma edgeCost_anchorC_eq_zero
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (v : V) :
    edgeCost G (finsetIndicator (anchorC G v)) = 0 := by
  simpa [anchorC, anchorA] using edgeCost_anchorA_eq_zero G htri v

theorem edgeCost_anchorLeftProfile
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (u v : V) :
    edgeCost G (anchorLeftProfile G u v) =
      2 * anchorP G u v *
          edgeBilin G (finsetIndicator (anchorA G u))
            (finsetIndicator (anchorB G u v)) +
        anchorP G u v ^ 2 *
          edgeCost G (finsetIndicator (anchorB G u v)) := by
  unfold anchorLeftProfile
  rw [edgeCost_add, edgeBilin_smul_right, edgeCost_smul,
    edgeCost_anchorA_eq_zero G htri u]
  ring

theorem edgeCost_anchorRightProfile
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (u v : V) :
    edgeCost G (anchorRightProfile G u v) =
      2 * (1 - anchorP G u v) *
          edgeBilin G (finsetIndicator (anchorC G v))
            (finsetIndicator (anchorB G u v)) +
        (1 - anchorP G u v) ^ 2 *
          edgeCost G (finsetIndicator (anchorB G u v)) := by
  unfold anchorRightProfile
  rw [edgeCost_add, edgeBilin_smul_right, edgeCost_smul,
    edgeCost_anchorC_eq_zero G htri v]
  ring

private theorem anchor_partition_cost
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (G.edgeFinset.card : ℚ) =
      2 * edgeBilin G (finsetIndicator (anchorA G u))
          (finsetIndicator (anchorB G u v)) +
      2 * edgeBilin G (finsetIndicator (anchorC G v))
          (finsetIndicator (anchorB G u v)) +
      anchorCrossQ G u v +
      edgeCost G (finsetIndicator (anchorB G u v)) := by
  classical
  have hdisj := anchorA_disjoint_anchorC G htri huv
  have hpartition : (fun _ : V ↦ (1 : ℚ)) = fun w ↦
      (finsetIndicator (anchorA G u) w +
        finsetIndicator (anchorC G v) w) +
      finsetIndicator (anchorB G u v) w := by
    funext w
    by_cases hA : w ∈ anchorA G u
    · have hC : w ∉ anchorC G v :=
        Finset.disjoint_left.mp hdisj hA
      simp [finsetIndicator, anchorB, hA, hC]
    · by_cases hC : w ∈ anchorC G v
      · simp [finsetIndicator, anchorB, hA, hC]
      · simp [finsetIndicator, anchorB, hA, hC]
  rw [← edgeCost_one G, hpartition, edgeCost_add, edgeCost_add,
    edgeBilin_add_left, edgeCost_anchorA_eq_zero G htri u,
    edgeCost_anchorC_eq_zero G htri v]
  unfold anchorCrossQ
  rw [edgeBilin_comm G (finsetIndicator (anchorC G v))]
  ring

/-- For a fixed anchor edge, one of the two explicit profiles has the paper's
quarter-of-the-missing-cross-edges bound. -/
theorem exists_anchor_profile_at_edge
    [Nonempty V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hsmall : ∀ w, 2 * G.degree w < Fintype.card V)
    {u v : V} (huv : G.Adj u v) :
    ∃ x : V → ℚ, IsFractionalHalf x ∧
      edgeCost G x ≤ ((G.edgeFinset.card : ℚ) - anchorCrossQ G u v) / 4 := by
  let p := anchorP G u v
  let qL := edgeCost G (anchorLeftProfile G u v)
  let qR := edgeCost G (anchorRightProfile G u v)
  obtain ⟨hp0, hp1⟩ := anchorP_mem_Icc G hsmall u v
  have hparts := anchor_partition_cost G htri huv
  have hL := edgeCost_anchorLeftProfile G htri u v
  have hR := edgeCost_anchorRightProfile G htri u v
  have havg : (1 - p) * qL + p * qR =
      p * (1 - p) * ((G.edgeFinset.card : ℚ) - anchorCrossQ G u v) := by
    dsimp [p, qL, qR]
    rw [hL, hR]
    nlinarith
  have hAB : 0 ≤ edgeBilin G (finsetIndicator (anchorA G u))
      (finsetIndicator (anchorB G u v)) := by
    apply edgeBilin_nonneg G
    · intro w
      by_cases hw : w ∈ anchorA G u <;> simp [finsetIndicator, hw]
    · intro w
      by_cases hw : w ∈ anchorB G u v <;> simp [finsetIndicator, hw]
  have hCB : 0 ≤ edgeBilin G (finsetIndicator (anchorC G v))
      (finsetIndicator (anchorB G u v)) := by
    apply edgeBilin_nonneg G
    · intro w
      by_cases hw : w ∈ anchorC G v <;> simp [finsetIndicator, hw]
    · intro w
      by_cases hw : w ∈ anchorB G u v <;> simp [finsetIndicator, hw]
  have hBB : 0 ≤ edgeCost G (finsetIndicator (anchorB G u v)) := by
    apply edgeCost_nonneg G
    intro w
    by_cases hw : w ∈ anchorB G u v <;> simp [finsetIndicator, hw]
  have hdiff : 0 ≤ (G.edgeFinset.card : ℚ) - anchorCrossQ G u v := by
    nlinarith [hparts]
  have hpquarter : p * (1 - p) ≤ (1 : ℚ) / 4 := by
    dsimp [p] at hp0 hp1 ⊢
    nlinarith [sq_nonneg (anchorP G u v - 1 / 2)]
  have havg_le : (1 - p) * qL + p * qR ≤
      ((G.edgeFinset.card : ℚ) - anchorCrossQ G u v) / 4 := by
    rw [havg]
    have := mul_le_mul_of_nonneg_right hpquarter hdiff
    convert this using 1
    ring
  have hp0' : 0 ≤ p := by simpa [p] using hp0
  have hp1' : p ≤ 1 := by simpa [p] using hp1
  by_cases hchoose : qL ≤ (1 - p) * qL + p * qR
  · refine ⟨anchorLeftProfile G u v,
      isFractionalHalf_anchorLeftProfile G htri hsmall huv, ?_⟩
    exact hchoose.trans havg_le
  · have hqR : qR ≤ (1 - p) * qL + p * qR := by
      by_contra hnot
      have hqL' : (1 - p) * qL + p * qR < qL := lt_of_not_ge hchoose
      have hqR' : (1 - p) * qL + p * qR < qR := lt_of_not_ge hnot
      by_cases hpzero : p = 0
      · norm_num [hpzero] at hchoose
      by_cases hpone : p = 1
      · norm_num [hpone] at hnot
      have hpPos : 0 < p := lt_of_le_of_ne hp0' (Ne.symm hpzero)
      have hpLt : p < 1 := lt_of_le_of_ne hp1' hpone
      have hleft := mul_lt_mul_of_pos_left hqL' (sub_pos.mpr hpLt)
      have hright := mul_lt_mul_of_pos_left hqR' hpPos
      nlinarith
    refine ⟨anchorRightProfile G u v,
      isFractionalHalf_anchorRightProfile G htri hsmall huv, ?_⟩
    exact hqR.trans havg_le

/-- The anchored cross-edge count as a well-defined function of an unordered
anchor edge. -/
def anchorCrossOnEdge (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : Sym2 V → ℚ :=
  Sym2.lift ⟨fun u v ↦ anchorCrossQ G u v, by
    intro u v
    unfold anchorCrossQ anchorA anchorC
    change 2 * edgeBilin G (finsetIndicator (G.neighborFinset u))
      (finsetIndicator (G.neighborFinset v)) =
        2 * edgeBilin G (finsetIndicator (G.neighborFinset v))
          (finsetIndicator (G.neighborFinset u))
    rw [edgeBilin_comm]⟩

@[simp]
theorem anchorCrossOnEdge_mk
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u v : V) :
    anchorCrossOnEdge G s(u, v) = anchorCrossQ G u v := by
  rfl

/-- The edge-anchor bound after supplying the exact `C4`/anchor double-count.
The separate `C4` soundness module proves this equality from the matrix trace
definition of `c4Hom`. -/
theorem exists_fractionalHalf_anchor_of_cross_sum
    [Nonempty V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hsmall : ∀ w, 2 * G.degree w < Fintype.card V)
    (hr : 0 < edgeDensityQ G)
    (hcross : 2 * (∑ e ∈ G.edgeFinset, anchorCrossOnEdge G e) = c4Hom G) :
    ∃ x : V → ℚ, IsFractionalHalf x ∧
      normalizedEdgeCostQ G x ≤
        edgeDensityQ G / 8 -
          c4DensityQ G / (4 * edgeDensityQ G) := by
  classical
  have hnNat : 0 < Fintype.card V := Fintype.card_pos
  have hn : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast hnNat
  have hm : (0 : ℚ) < (G.edgeFinset.card : ℚ) := by
    have hmNat : 0 < G.edgeFinset.card := by
      rw [Nat.pos_iff_ne_zero]
      intro hm0
      simp [edgeDensityQ, hm0] at hr
    exact_mod_cast hmNat
  have hnonempty : G.edgeFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    simp [hempty] at hm
  let avg : ℚ := c4Hom G / (2 * (G.edgeFinset.card : ℚ))
  have havg_sum : ∑ _e ∈ G.edgeFinset, avg ≤
      ∑ e ∈ G.edgeFinset, anchorCrossOnEdge G e := by
    have heq : ∑ _e ∈ G.edgeFinset, avg =
        ∑ e ∈ G.edgeFinset, anchorCrossOnEdge G e := by
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp [avg]
      field_simp [ne_of_gt hm]
      nlinarith [hcross]
    exact heq.le
  obtain ⟨e, he, heavg⟩ := Finset.exists_le_of_sum_le hnonempty havg_sum
  induction e using Sym2.inductionOn with
  | _ u v =>
      have huv : G.Adj u v := by simpa using he
      obtain ⟨x, hxhalf, hxcost⟩ :=
        exists_anchor_profile_at_edge G htri hsmall huv
      refine ⟨x, hxhalf, ?_⟩
      have hcrossLower : avg ≤ anchorCrossQ G u v := by
        simpa using heavg
      unfold normalizedEdgeCostQ edgeDensityQ c4DensityQ
      have hn2 : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := sq_pos_of_pos hn
      have hn4 : (0 : ℚ) < (Fintype.card V : ℚ) ^ 4 := by positivity
      have hrden : (0 : ℚ) <
          4 * (2 * (G.edgeFinset.card : ℚ) /
            (Fintype.card V : ℚ) ^ 2) := by positivity
      rw [div_le_iff₀ hn2]
      have hlocal := hxcost
      dsimp [avg] at hcrossLower
      field_simp at hcrossLower ⊢
      nlinarith

/-- The complete high-density construction, conditional only on the exact
anchor/`C4` double-count exported by the finite `C4` soundness module. -/
theorem exists_highDensity_profile_of_cross_sum
    [Nonempty V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hc4 : C4FlagCertificate G)
    (hcross : 2 * (∑ e ∈ G.edgeFinset, anchorCrossOnEdge G e) = c4Hom G)
    (hr : (7 / 22 : ℚ) ≤ edgeDensityQ G) :
    ∃ x : V → ℚ, IsFractionalHalf x ∧ normalizedEdgeCost G x < target := by
  classical
  by_cases hlarge : ∃ v : V, Fintype.card V ≤ 2 * G.degree v
  · obtain ⟨v, hv⟩ := hlarge
    obtain ⟨x, hxhalf, hxcost⟩ :=
      exists_zeroCost_half_of_largeDegree G htri hv
    refine ⟨x, hxhalf, ?_⟩
    unfold normalizedEdgeCost
    rw [hxcost]
    norm_num [target]
  · have hsmall : ∀ v : V, 2 * G.degree v < Fintype.card V := by
      intro v
      have := not_le.mp (not_exists.mp hlarge v)
      omega
    have hrpos : 0 < edgeDensityQ G := lt_of_lt_of_le (by norm_num) hr
    obtain ⟨x, hxhalf, hxanchor⟩ :=
      exists_fractionalHalf_anchor_of_cross_sum G htri hsmall hrpos hcross
    have hnNat : 0 < Fintype.card V := Fintype.card_pos
    have hc4Q := c4DensityQ_ge_of_C4FlagCertificate G hnNat hc4
    have hrR : densitySplit ≤ edgeDensity G := by
      rw [← edgeDensityQ_cast]
      have hcast : ((7 / 22 : ℚ) : ℝ) ≤ (edgeDensityQ G : ℝ) :=
        Rat.cast_le.mpr hr
      norm_num [densitySplit] at hcast ⊢
      exact hcast
    have hrposR : 0 < edgeDensity G := lt_of_lt_of_le (by norm_num [densitySplit]) hrR
    have hanchorR : normalizedEdgeCost G x ≤
        edgeDensity G / 8 - (c4DensityQ G : ℝ) / (4 * edgeDensity G) := by
      rw [← normalizedEdgeCostQ_cast, ← edgeDensityQ_cast]
      exact_mod_cast hxanchor
    have hc4R : edgeDensity G ^ 3 - gamma * edgeDensity G ≤
        (c4DensityQ G : ℝ) := by
      rw [← edgeDensityQ_cast]
      have hgamma : (c4FlagGamma : ℝ) = gamma := by
        norm_num [c4FlagGamma, gamma]
      rw [← hgamma, ← Rat.cast_pow, ← Rat.cast_mul, ← Rat.cast_sub]
      exact Rat.cast_le.mpr hc4Q
    have henv := highEnvelope_of_anchor_c4 hrposR hanchorR hc4R
    exact ⟨x, hxhalf, high_density_certificate hrR henv⟩

end

end Erdos128
