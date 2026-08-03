import Erdos128.C4Certificate.Defs

set_option linter.style.header false

namespace Erdos128.C4Certificate

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem maskAdj_inducedMask_row5
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) (j : Fin 6) :
    maskAdj (inducedMask G x) 5 j = decide (G.Adj (x 5) (x j)) := by
  fin_cases j
  · change decide (G.Adj (x 0) (x 5)) = decide (G.Adj (x 5) (x 0))
    exact Bool.decide_congr (G.adj_comm _ _)
  · change decide (G.Adj (x 1) (x 5)) = decide (G.Adj (x 5) (x 1))
    exact Bool.decide_congr (G.adj_comm _ _)
  · change decide (G.Adj (x 2) (x 5)) = decide (G.Adj (x 5) (x 2))
    exact Bool.decide_congr (G.adj_comm _ _)
  · change decide (G.Adj (x 3) (x 5)) = decide (G.Adj (x 5) (x 3))
    exact Bool.decide_congr (G.adj_comm _ _)
  · change decide (G.Adj (x 4) (x 5)) = decide (G.Adj (x 5) (x 4))
    exact Bool.decide_congr (G.adj_comm _ _)
  · change false = decide (G.Adj (x 5) (x 5))
    simp

end Erdos128.C4Certificate
