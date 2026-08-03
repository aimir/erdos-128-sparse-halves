import Erdos128.C4Certificate.Data
import Erdos128.C4Certificate.MomentsCore

set_option linter.style.header false

/-!
# Complete finite moment tables

This compatibility module adds the complete 720-order aggregate to the
per-order machinery in `MomentsCore`.  Checkpoint computations should import
the core module so they do not elaborate `allOrders` or the certificate data.
-/

namespace Erdos128.C4Certificate

/-- The ten integer moment matrices accumulated over all 720 label orders. -/
def momentTables (m : Mask) : MomentTables :=
  allOrders.foldl (addOrderMoments m) emptyMomentTables

theorem momentTables_entry_eq_momentCount (m : Mask) (block : Block)
    (k i j : Nat) (hslot : blockSlot block = some k)
    (hi : i < (blockKeys block).length)
    (hj : j < (blockKeys block).length) :
    tableEntry (momentTables m) block i j = momentCount block m i j := by
  rw [momentTables, foldl_addOrderMoments_entry m allOrders emptyMomentTables
    block k i j emptyMomentTables_sized hslot hi hj]
  rw [emptyMomentTables_entry block k i j hslot]
  simp [momentCount, pairCount]

end Erdos128.C4Certificate
