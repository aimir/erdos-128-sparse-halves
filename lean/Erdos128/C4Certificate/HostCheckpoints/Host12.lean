import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host12.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host12.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host12.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host12.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host12.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host12.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host12Checkpoint :
    fastMomentTables (maskOfNat 60) =
      host12Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 60)) state)
      host12Checkpoint0 = host12Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host12_chunk0]
  rw [host12_chunk1]
  rw [host12_chunk2]
  rw [host12_chunk3]
  rw [host12_chunk4]
  rw [host12_chunk5]

end Erdos128.C4Certificate
