import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host37.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host37.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host37.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host37.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host37.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host37.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host37Checkpoint :
    fastMomentTables (maskOfNat 23221) =
      host37Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 23221)) state)
      host37Checkpoint0 = host37Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host37_chunk0]
  rw [host37_chunk1]
  rw [host37_chunk2]
  rw [host37_chunk3]
  rw [host37_chunk4]
  rw [host37_chunk5]

end Erdos128.C4Certificate
