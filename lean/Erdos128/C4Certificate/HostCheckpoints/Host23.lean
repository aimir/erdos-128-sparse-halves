import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host23.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host23.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host23.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host23.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host23.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host23.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host23Checkpoint :
    fastMomentTables (maskOfNat 24620) =
      host23Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 24620)) state)
      host23Checkpoint0 = host23Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host23_chunk0]
  rw [host23_chunk1]
  rw [host23_chunk2]
  rw [host23_chunk3]
  rw [host23_chunk4]
  rw [host23_chunk5]

end Erdos128.C4Certificate
