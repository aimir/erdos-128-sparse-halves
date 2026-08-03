import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host24.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host24.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host24.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host24.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host24.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host24.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host24Checkpoint :
    fastMomentTables (maskOfNat 1731) =
      host24Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 1731)) state)
      host24Checkpoint0 = host24Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host24_chunk0]
  rw [host24_chunk1]
  rw [host24_chunk2]
  rw [host24_chunk3]
  rw [host24_chunk4]
  rw [host24_chunk5]

end Erdos128.C4Certificate
