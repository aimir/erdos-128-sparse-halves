import Erdos128.ExternalInputs
import Erdos128.RoundingFinal
import Erdos128.SimpleBound

set_option linter.style.header false

/-!
# Connecting finite graphs to the analytic certificate

This module states the graph-facing endpoint of the formalized calculation.
The certificate is deliberately explicit: it contains a fractional half and
the analytic inequalities needed to bound that particular profile.
-/

namespace Erdos128

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The normalized edge density `2 e(G) / |V|²`. -/
def edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ 2

/-- The normalized quadratic cost of a rational vertex profile. -/
def normalizedEdgeCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℚ) : ℝ :=
  (edgeCost G x : ℝ) / (Fintype.card V : ℝ) ^ 2

/-- A fractional half with normalized edge cost at most `B`. -/
def HasNormalizedFractionalHalfBound
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ) : Prop :=
  ∃ x : V → ℚ, IsFractionalHalf x ∧ normalizedEdgeCost G x ≤ B

/--
The explicit interface between a finite triangle-free graph and the analytic
part of the simplified proof.  Constructing this object is exactly where the
edge-anchor, max-cut, cubic-neighbourhood, and flag-algebra arguments belong.
-/
def SimplifiedGraphCertificate
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.CliqueFree 3 ∧
    BCLCutCertificate G ∧
    C4FlagCertificate G ∧
    ∃ profile : V → ℚ,
        IsFractionalHalf profile ∧
        SimplifiedCertificate (normalizedEdgeCost G profile) (edgeDensity G)

/-- A graph certificate yields the simplified normalized fractional bound. -/
theorem normalized_fractional_131_5000_of_certificate
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcert : SimplifiedGraphCertificate G) :
    HasNormalizedFractionalHalfBound G target := by
  obtain ⟨_, _, _, profile, hhalf, hanalytic⟩ := hcert
  refine ⟨profile, hhalf, ?_⟩
  exact (bound_of_simplified_certificate hanalytic).le

/-- For a nonempty graph, the graph certificate gives an actual
`⌊|V| / 2⌋`-vertex set with at most `(131 / 5000) |V|²` induced edges. -/
theorem sparse_half_131_5000_of_certificate
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcert : SimplifiedGraphCertificate G) :
    HasSparseHalf G
      ((131 / 5000 : ℚ) * (Fintype.card V : ℚ) ^ 2) := by
  obtain ⟨_, _, _, profile, hhalf, hanalytic⟩ := hcert
  have hnormalized : normalizedEdgeCost G profile < target :=
    bound_of_simplified_certificate hanalytic
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn
  have hcostR : (edgeCost G profile : ℝ) <
      target * (Fintype.card V : ℝ) ^ 2 := by
    exact (div_lt_iff₀ hn2).mp hnormalized
  have hcostQ : edgeCost G profile <
      (131 / 5000 : ℚ) * (Fintype.card V : ℚ) ^ 2 := by
    rw [← Rat.cast_lt (K := ℝ)]
    norm_num [target] at hcostR ⊢
    exact hcostR
  apply hasSparseHalf_of_hasFractionalHalfBound G
  exact ⟨profile, hhalf, hcostQ.le⟩

end

end Erdos128
