import Erdos128.C4Certificate.FastMomentsCore
import Erdos128.C4Certificate.Moments

set_option linter.style.header false

/-!
# Complete memory-bounded moment evaluator

This compatibility module adds the complete 720-order aggregate to the
per-order evaluator in `FastMomentsCore`.
-/

namespace Erdos128.C4Certificate

/-- The named-field moment matrices accumulated over all 720 label orders. -/
def fastMomentTables (m : Mask) : FastMomentTables :=
  allOrders.foldl (addFastOrderMoments m) emptyFastMomentTables

theorem toMomentTables_fastMomentTables (m : Mask) :
    (fastMomentTables m).toMomentTables = momentTables m := by
  rw [fastMomentTables, momentTables,
    toMomentTables_foldl_addFastOrderMoments]
  rfl

end Erdos128.C4Certificate
