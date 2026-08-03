import Erdos128.C4Certificate.Defs

set_option linter.style.header false

namespace Erdos128.C4Certificate

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem maskAdj_inducedMask_row0
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) (j : Fin 6) :
    maskAdj (inducedMask G x) 0 j = decide (G.Adj (x 0) (x j)) := by
  fin_cases j
  · change false = decide (G.Adj (x 0) (x 0))
    simp
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end Erdos128.C4Certificate
