import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host27.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host27.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host27.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host27.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host27.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host27.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host27Checkpoint :
    fastMomentTables (maskOfNat 15426) =
      host27Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 15426)) state)
      host27Checkpoint0 = host27Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host27_chunk0]
  rw [host27_chunk1]
  rw [host27_chunk2]
  rw [host27_chunk3]
  rw [host27_chunk4]
  rw [host27_chunk5]

end Erdos128.C4Certificate
