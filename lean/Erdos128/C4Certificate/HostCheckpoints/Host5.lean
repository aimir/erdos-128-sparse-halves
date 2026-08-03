import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host5.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host5.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host5.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host5.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host5.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host5.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host5Checkpoint :
    fastMomentTables (maskOfNat 20496) =
      host5Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 20496)) state)
      host5Checkpoint0 = host5Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host5_chunk0]
  rw [host5_chunk1]
  rw [host5_chunk2]
  rw [host5_chunk3]
  rw [host5_chunk4]
  rw [host5_chunk5]

end Erdos128.C4Certificate
