import Erdos128.GraphRational
import Erdos128.GraphCertificate

set_option linter.style.header false

/-!
# Exact casts between rational and real graph normalizations
-/

namespace Erdos128

noncomputable section

universe u

variable {V : Type u} [Fintype V]

theorem normalizedEdgeCostQ_cast
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) :
    (normalizedEdgeCostQ G x : ℝ) = normalizedEdgeCost G x := by
  simp [normalizedEdgeCostQ, normalizedEdgeCost, Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast]

theorem edgeDensityQ_cast
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeDensityQ G : ℝ) = edgeDensity G := by
  simp [edgeDensityQ, edgeDensity, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast]

end

end Erdos128
