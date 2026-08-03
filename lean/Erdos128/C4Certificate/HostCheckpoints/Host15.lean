import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host15.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host15.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host15.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host15.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host15.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host15.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host15Checkpoint :
    fastMomentTables (maskOfNat 4776) =
      host15Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 4776)) state)
      host15Checkpoint0 = host15Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host15_chunk0]
  rw [host15_chunk1]
  rw [host15_chunk2]
  rw [host15_chunk3]
  rw [host15_chunk4]
  rw [host15_chunk5]

end Erdos128.C4Certificate
