import Erdos128.C4Certificate.Soundness
import Erdos128.DeepMindTarget
import Erdos128.GraphCasts
import Erdos128.LowDensityConstruction
import Erdos128.RoundingFinal

set_option linter.style.header false

/-!
# Integrated `131 / 5000` sparse-half bound

This file joins the high- and low-density constructions.  The only remaining
inputs are explicit proofs of the BCL max-cut certificate and the `C₄`
flag-algebra certificate for each triangle-free graph.
-/

namespace Erdos128

open scoped BigOperators

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The high- and low-density constructions together give a fractional half
strictly below `131 / 5000`, assuming the two external graph certificates. -/
theorem exists_fractionalHalf_normalized_lt_131_5000
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hcut : BCLCutCertificate G)
    (hc4 : C4FlagCertificate G) :
    ∃ x : V → ℚ,
      IsFractionalHalf x ∧ normalizedEdgeCost G x < target := by
  by_cases hdensity : (7 / 22 : ℚ) ≤ edgeDensityQ G
  · exact C4Certificate.exists_highDensity_profile G htri hc4 hdensity
  · have hdensity' : edgeDensityQ G ≤ (7 / 22 : ℚ) :=
      (not_le.mp hdensity).le
    obtain ⟨x, a, μ, hx, ha0, ha1, hμ0, hμcap, hcost⟩ :=
      exists_lowDensity_profile G htri hcut hdensity'
    have hμcapR : (μ : ℝ) ≤ LowDensity.Cap (a : ℝ) := by
      have hcast : (μ : ℝ) ≤ (OrientedBCLCut.capQ a : ℝ) :=
        (Rat.cast_le (K := ℝ)).mpr hμcap
      simpa [OrientedBCLCut.capQ, LowDensity.Cap, LowDensity.I0,
        LowDensity.C, Rat.cast_mul, Rat.cast_div, Rat.cast_sub,
        Rat.cast_one, Rat.cast_pow] using hcast
    have ha1R : (a : ℝ) ≤ 1 / 2 := by
      have hcast : (a : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) :=
        (Rat.cast_le (K := ℝ)).mpr ha1
      norm_num at hcast ⊢
      exact hcast
    have hcalculus :
        LowDensity.F (a : ℝ) (μ : ℝ) < (131 / 5000 : ℝ) :=
      LowDensity.calculus_bound
        (by exact_mod_cast ha0) ha1R
        (by exact_mod_cast hμ0) hμcapR
    refine ⟨x, hx, ?_⟩
    have hcostR :
        normalizedEdgeCost G x ≤ LowDensity.F (a : ℝ) (μ : ℝ) := by
      rw [← normalizedEdgeCostQ_cast G x,
        ← lowFQ_cast_eq_LowDensity_F ha0 ha1]
      exact_mod_cast hcost
    exact hcostR.trans_lt hcalculus

/-- The integrated fractional bound rounds to an actual floor-sized half. -/
theorem sparse_half_131_5000_of_external_certificates
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hcut : BCLCutCertificate G)
    (hc4 : C4FlagCertificate G) :
    HasSparseHalf G
      ((131 / 5000 : ℚ) * (Fintype.card V : ℚ) ^ 2) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hempty =>
      letI : IsEmpty V := hempty
      refine ⟨∅, by simp, ?_⟩
      simp [edgeCountOn]
  | inr hnonempty =>
      letI : Nonempty V := hnonempty
      obtain ⟨x, hx, hnormalized⟩ :=
        exists_fractionalHalf_normalized_lt_131_5000 G htri hcut hc4
      have hn : (0 : ℚ) < (Fintype.card V : ℚ) := by
        exact_mod_cast Fintype.card_pos
      have hn2 : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := sq_pos_of_pos hn
      have hnormalizedQ :
          normalizedEdgeCostQ G x < (131 / 5000 : ℚ) := by
        rw [← Rat.cast_lt (K := ℝ)]
        rw [normalizedEdgeCostQ_cast]
        norm_num [target] at hnormalized ⊢
        exact hnormalized
      have hcost :
          edgeCost G x <
            (131 / 5000 : ℚ) * (Fintype.card V : ℚ) ^ 2 := by
        exact (div_lt_iff₀ hn2).mp hnormalizedQ
      apply hasSparseHalf_of_hasFractionalHalfBound G
      exact ⟨x, hx, hcost.le⟩

/-- A proof-provider formulation of the BCL theorem at precisely the strength
used by the integrated argument. -/
def BCLCutCertificateProvider : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → BCLCutCertificate G

/-- A proof-provider formulation of the certified `C₄` inequality at
precisely the strength used by the integrated argument. -/
def C4FlagCertificateProvider : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → C4FlagCertificate G

/-- The exact DeepMind/Formal Conjectures proposition with threshold
`131 / 5000`, conditional only on the two explicit theorem providers. -/
theorem formalConjecturesStatement131_5000_of_certificate_providers
    (hBCL : BCLCutCertificateProvider)
    (hC4 : C4FlagCertificateProvider) :
    FormalConjecturesStatement131_5000 := by
  apply formalConjecturesStatement_of_sparseHalf 131 5000
  intro W _ _ G _ htri
  obtain ⟨S, hcard, hcost⟩ :=
    sparse_half_131_5000_of_external_certificates G htri
      (hBCL W G htri) (hC4 W G htri)
  refine ⟨S, hcard, ?_⟩
  have hcleared :
      (5000 : ℚ) * edgeCountOn G S ≤
        131 * (Fintype.card W : ℚ) ^ 2 := by
    norm_num at hcost ⊢
    linarith
  exact_mod_cast hcleared

/-- The solved-answer wrapper in the same shape as the upstream declaration,
again exposing only the two outstanding theorem providers. -/
theorem formalConjecturesAnswerTrue_iff_131_5000_of_certificate_providers
    (hBCL : BCLCutCertificateProvider)
    (hC4 : C4FlagCertificateProvider) :
    True ↔ FormalConjecturesStatement131_5000 :=
  formalConjecturesAnswerTrue_iff_131_5000
    (formalConjecturesStatement131_5000_of_certificate_providers hBCL hC4)

end

end Erdos128
