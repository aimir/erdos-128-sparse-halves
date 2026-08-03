import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host8.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host8.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host8.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host8.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host8.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host8.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host8Checkpoint :
    fastMomentTables (maskOfNat 24588) =
      host8Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 24588)) state)
      host8Checkpoint0 = host8Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host8_chunk0]
  rw [host8_chunk1]
  rw [host8_chunk2]
  rw [host8_chunk3]
  rw [host8_chunk4]
  rw [host8_chunk5]

end Erdos128.C4Certificate
