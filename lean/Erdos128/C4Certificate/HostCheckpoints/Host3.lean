import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host3.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host3.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host3.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host3.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host3.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host3.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host3Checkpoint :
    fastMomentTables (maskOfNat 96) =
      host3Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 96)) state)
      host3Checkpoint0 = host3Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host3_chunk0]
  rw [host3_chunk1]
  rw [host3_chunk2]
  rw [host3_chunk3]
  rw [host3_chunk4]
  rw [host3_chunk5]

end Erdos128.C4Certificate
