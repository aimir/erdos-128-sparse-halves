import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host1.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host1.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host1.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host1.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host1.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host1.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host1Checkpoint :
    fastMomentTables (maskOfNat 16384) =
      host1Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 16384)) state)
      host1Checkpoint0 = host1Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host1_chunk0]
  rw [host1_chunk1]
  rw [host1_chunk2]
  rw [host1_chunk3]
  rw [host1_chunk4]
  rw [host1_chunk5]

end Erdos128.C4Certificate
