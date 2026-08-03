import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host0.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host0.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host0.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host0.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host0.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host0.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host0Checkpoint :
    fastMomentTables (maskOfNat 0) =
      host0Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 0)) state)
      host0Checkpoint0 = host0Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host0_chunk0]
  rw [host0_chunk1]
  rw [host0_chunk2]
  rw [host0_chunk3]
  rw [host0_chunk4]
  rw [host0_chunk5]

end Erdos128.C4Certificate
