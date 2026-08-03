import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host18.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host18.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host18.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host18.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host18.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host18.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host18Checkpoint :
    fastMomentTables (maskOfNat 929) =
      host18Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 929)) state)
      host18Checkpoint0 = host18Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host18_chunk0]
  rw [host18_chunk1]
  rw [host18_chunk2]
  rw [host18_chunk3]
  rw [host18_chunk4]
  rw [host18_chunk5]

end Erdos128.C4Certificate
