import Erdos128.C4Certificate.InducedMaskBasics.Row0
import Erdos128.C4Certificate.InducedMaskBasics.Row1
import Erdos128.C4Certificate.InducedMaskBasics.Row2
import Erdos128.C4Certificate.InducedMaskBasics.Row3
import Erdos128.C4Certificate.InducedMaskBasics.Row4
import Erdos128.C4Certificate.InducedMaskBasics.Row5

set_option linter.style.header false

/-!
# Lightweight induced-mask coordinate bridge

This small checkpoint isolates the finite verification connecting the
hard-coded fifteen-edge mask to graph adjacency.  Keeping it separate avoids
loading the much larger global `Soundness` development in relabelling files.
-/

namespace Erdos128.C4Certificate

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem maskAdj_inducedMask_basic
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Fin 6 → V) (i j : Fin 6) :
    maskAdj (inducedMask G x) i j = decide (G.Adj (x i) (x j)) := by
  fin_cases i
  · exact maskAdj_inducedMask_row0 G x j
  · exact maskAdj_inducedMask_row1 G x j
  · exact maskAdj_inducedMask_row2 G x j
  · exact maskAdj_inducedMask_row3 G x j
  · exact maskAdj_inducedMask_row4 G x j
  · exact maskAdj_inducedMask_row5 G x j

end Erdos128.C4Certificate
