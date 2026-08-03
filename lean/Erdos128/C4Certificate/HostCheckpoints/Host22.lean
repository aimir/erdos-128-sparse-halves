import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host22.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host22.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host22.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host22.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host22.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host22.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host22Checkpoint :
    fastMomentTables (maskOfNat 21009) =
      host22Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 21009)) state)
      host22Checkpoint0 = host22Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host22_chunk0]
  rw [host22_chunk1]
  rw [host22_chunk2]
  rw [host22_chunk3]
  rw [host22_chunk4]
  rw [host22_chunk5]

end Erdos128.C4Certificate
