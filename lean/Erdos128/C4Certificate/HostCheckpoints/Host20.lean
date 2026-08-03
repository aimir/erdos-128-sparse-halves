import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host20.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host20.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host20.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host20.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host20.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host20.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host20Checkpoint :
    fastMomentTables (maskOfNat 9313) =
      host20Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 9313)) state)
      host20Checkpoint0 = host20Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host20_chunk0]
  rw [host20_chunk1]
  rw [host20_chunk2]
  rw [host20_chunk3]
  rw [host20_chunk4]
  rw [host20_chunk5]

end Erdos128.C4Certificate
