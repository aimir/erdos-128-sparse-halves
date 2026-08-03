import Erdos128.LowDensity

set_option linter.style.header false

/-!
# The elementary certificate behind the `131 / 5000` bound

This file formalizes the exact real-algebra and one-variable optimization in
`sparse_halves_simple.tex`.  The graph-theoretic reductions (which depend in
particular on the Balogh--Clemen--Lidický max-cut theorem and the flag-algebra
`C₄` inequality) are deliberately packaged as an explicit hypothesis in the
final theorem.
-/

namespace Erdos128

open Set

noncomputable section

abbrev target : ℝ := 131 / 5000
abbrev densitySplit : ℝ := 7 / 22
abbrev M0 : ℝ := 7 / 44
abbrev I0 : ℝ := 2 / 47
abbrev gamma : ℝ := 3 / 64 + 1 / 50000000000
abbrev aStar : ℝ := 88 / 417
abbrev delta : ℝ := M0 - I0

def c (a : ℝ) : ℝ := 1 - a

def P (a : ℝ) : ℝ := I0 + delta * a

def highEnvelope (r : ℝ) : ℝ := r / 8 - r ^ 2 / 4 + gamma / 4

/-- The real-algebra step from the edge-anchor and `C₄` inequalities to the
high-density envelope. -/
theorem highEnvelope_of_anchor_c4 {r t4 b : ℝ}
    (hr : 0 < r)
    (hanchor : b ≤ r / 8 - t4 / (4 * r))
    (hc4 : r ^ 3 - gamma * r ≤ t4) :
    b ≤ highEnvelope r := by
  have hdenom : 0 < 4 * r := by positivity
  have hdiv : (r ^ 3 - gamma * r) / (4 * r) ≤ t4 / (4 * r) :=
    (div_le_div_iff_of_pos_right hdenom).2 hc4
  calc
    b ≤ r / 8 - t4 / (4 * r) := hanchor
    _ ≤ r / 8 - (r ^ 3 - gamma * r) / (4 * r) :=
      sub_le_sub_left hdiv (r / 8)
    _ = highEnvelope r := by
      dsimp [highEnvelope]
      field_simp [ne_of_gt hr]
      ring

lemma constants_positive :
    (0 : ℝ) < I0 ∧ I0 < M0 ∧ 0 < aStar ∧ aStar < 1 / 2 := by
  norm_num [I0, M0, aStar]

lemma gamma_lt : gamma < (47 : ℝ) / 1000 := by
  norm_num [gamma]

lemma target_lt_razborov : target < (27 : ℝ) / 1024 := by
  norm_num [target]

lemma highEnvelope_at_split : highEnvelope densitySplit < target := by
  norm_num [highEnvelope, densitySplit, gamma, target]

theorem high_density_certificate {r b : ℝ}
    (hr : densitySplit ≤ r) (hb : b ≤ highEnvelope r) : b < target := by
  have hrs : 0 ≤ r - densitySplit := sub_nonneg.mpr hr
  have hslope : 1 / 8 - (r + densitySplit) / 4 ≤ (0 : ℝ) := by
    norm_num [densitySplit] at hr ⊢
    linarith
  have hprod : (r - densitySplit) * (1 / 8 - (r + densitySplit) / 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hrs hslope
  have hmono : highEnvelope r ≤ highEnvelope densitySplit := by
    dsimp [highEnvelope]
    nlinarith
  exact hb.trans_lt (hmono.trans_lt highEnvelope_at_split)

/-!
`SimplifiedCertificate` is the precise trust boundary of this formalization.
Its two fields are the high- and low-density reductions supplied by the
graph-theoretic part of the paper.  Everything after those reductions is
proved here and in `Erdos128.LowDensity`.
-/

structure SimplifiedCertificate (b r : ℝ) : Prop where
  high : densitySplit ≤ r → b ≤ highEnvelope r
  low : r < densitySplit →
    ∃ a μ : ℝ,
      0 ≤ a ∧ a ≤ 1 / 2 ∧
      0 ≤ μ ∧ μ ≤ LowDensity.Cap a ∧
      b ≤ LowDensity.F a μ

theorem bound_of_simplified_certificate {b r : ℝ}
    (hcert : SimplifiedCertificate b r) : b < target := by
  by_cases hr : densitySplit ≤ r
  · exact high_density_certificate hr (hcert.high hr)
  · have hrlow : r < densitySplit := not_le.mp hr
    obtain ⟨a, μ, ha0, ha1, hμ0, hμcap, hb⟩ := hcert.low hrlow
    exact hb.trans_lt (LowDensity.calculus_bound ha0 ha1 hμ0 hμcap)

end

end Erdos128
