import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host25.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host25.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host25.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host25.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host25.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host25.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host25Checkpoint :
    fastMomentTables (maskOfNat 126) =
      host25Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 126)) state)
      host25Checkpoint0 = host25Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host25_chunk0]
  rw [host25_chunk1]
  rw [host25_chunk2]
  rw [host25_chunk3]
  rw [host25_chunk4]
  rw [host25_chunk5]

end Erdos128.C4Certificate
