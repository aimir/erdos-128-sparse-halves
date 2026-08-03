import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host6.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host6.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host6.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host6.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host6.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host6.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host6Checkpoint :
    fastMomentTables (maskOfNat 6400) =
      host6Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 6400)) state)
      host6Checkpoint0 = host6Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host6_chunk0]
  rw [host6_chunk1]
  rw [host6_chunk2]
  rw [host6_chunk3]
  rw [host6_chunk4]
  rw [host6_chunk5]

end Erdos128.C4Certificate
