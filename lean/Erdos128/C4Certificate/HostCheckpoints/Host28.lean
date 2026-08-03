import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host28.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host28.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host28.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host28.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host28.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host28.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host28Checkpoint :
    fastMomentTables (maskOfNat 1752) =
      host28Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 1752)) state)
      host28Checkpoint0 = host28Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host28_chunk0]
  rw [host28_chunk1]
  rw [host28_chunk2]
  rw [host28_chunk3]
  rw [host28_chunk4]
  rw [host28_chunk5]

end Erdos128.C4Certificate
