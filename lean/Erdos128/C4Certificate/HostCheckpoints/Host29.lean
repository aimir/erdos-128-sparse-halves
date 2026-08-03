import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host29.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host29.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host29.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host29.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host29.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host29.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host29Checkpoint :
    fastMomentTables (maskOfNat 4905) =
      host29Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 4905)) state)
      host29Checkpoint0 = host29Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host29_chunk0]
  rw [host29_chunk1]
  rw [host29_chunk2]
  rw [host29_chunk3]
  rw [host29_chunk4]
  rw [host29_chunk5]

end Erdos128.C4Certificate
