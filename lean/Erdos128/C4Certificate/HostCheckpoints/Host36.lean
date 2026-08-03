import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host36.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host36.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host36.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host36.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host36.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host36.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host36Checkpoint :
    fastMomentTables (maskOfNat 23217) =
      host36Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 23217)) state)
      host36Checkpoint0 = host36Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host36_chunk0]
  rw [host36_chunk1]
  rw [host36_chunk2]
  rw [host36_chunk3]
  rw [host36_chunk4]
  rw [host36_chunk5]

end Erdos128.C4Certificate
