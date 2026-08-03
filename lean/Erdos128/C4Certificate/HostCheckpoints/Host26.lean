import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host26.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host26.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host26.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host26.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host26.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host26.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host26Checkpoint :
    fastMomentTables (maskOfNat 8302) =
      host26Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 8302)) state)
      host26Checkpoint0 = host26Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host26_chunk0]
  rw [host26_chunk1]
  rw [host26_chunk2]
  rw [host26_chunk3]
  rw [host26_chunk4]
  rw [host26_chunk5]

end Erdos128.C4Certificate
