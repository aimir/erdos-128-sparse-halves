import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host32.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host32.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host32.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host32.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host32.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host32.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host32Checkpoint :
    fastMomentTables (maskOfNat 26850) =
      host32Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 26850)) state)
      host32Checkpoint0 = host32Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host32_chunk0]
  rw [host32_chunk1]
  rw [host32_chunk2]
  rw [host32_chunk3]
  rw [host32_chunk4]
  rw [host32_chunk5]

end Erdos128.C4Certificate
