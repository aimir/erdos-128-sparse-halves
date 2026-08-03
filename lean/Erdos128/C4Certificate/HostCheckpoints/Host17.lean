import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host17.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host17.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host17.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host17.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host17.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host17.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host17Checkpoint :
    fastMomentTables (maskOfNat 26896) =
      host17Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 26896)) state)
      host17Checkpoint0 = host17Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host17_chunk0]
  rw [host17_chunk1]
  rw [host17_chunk2]
  rw [host17_chunk3]
  rw [host17_chunk4]
  rw [host17_chunk5]

end Erdos128.C4Certificate
