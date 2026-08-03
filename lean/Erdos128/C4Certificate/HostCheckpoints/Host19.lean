import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host19.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host19.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host19.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host19.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host19.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host19.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host19Checkpoint :
    fastMomentTables (maskOfNat 12295) =
      host19Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 12295)) state)
      host19Checkpoint0 = host19Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host19_chunk0]
  rw [host19_chunk1]
  rw [host19_chunk2]
  rw [host19_chunk3]
  rw [host19_chunk4]
  rw [host19_chunk5]

end Erdos128.C4Certificate
