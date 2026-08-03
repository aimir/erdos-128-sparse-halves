import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host10.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host10.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host10.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host10.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host10.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host10.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host10Checkpoint :
    fastMomentTables (maskOfNat 4680) =
      host10Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 4680)) state)
      host10Checkpoint0 = host10Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host10_chunk0]
  rw [host10_chunk1]
  rw [host10_chunk2]
  rw [host10_chunk3]
  rw [host10_chunk4]
  rw [host10_chunk5]

end Erdos128.C4Certificate
