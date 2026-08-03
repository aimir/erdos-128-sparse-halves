import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host31.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host31.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host31.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host31.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host31.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host31.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host31Checkpoint :
    fastMomentTables (maskOfNat 23202) =
      host31Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 23202)) state)
      host31Checkpoint0 = host31Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host31_chunk0]
  rw [host31_chunk1]
  rw [host31_chunk2]
  rw [host31_chunk3]
  rw [host31_chunk4]
  rw [host31_chunk5]

end Erdos128.C4Certificate
