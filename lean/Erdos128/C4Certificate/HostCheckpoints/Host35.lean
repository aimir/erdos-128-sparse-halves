import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host35.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host35.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host35.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host35.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host35.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host35.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host35Checkpoint :
    fastMomentTables (maskOfNat 15768) =
      host35Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 15768)) state)
      host35Checkpoint0 = host35Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host35_chunk0]
  rw [host35_chunk1]
  rw [host35_chunk2]
  rw [host35_chunk3]
  rw [host35_chunk4]
  rw [host35_chunk5]

end Erdos128.C4Certificate
