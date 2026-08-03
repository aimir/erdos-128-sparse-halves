import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host33.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host33.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host33.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host33.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host33.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host33.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host33Checkpoint :
    fastMomentTables (maskOfNat 21045) =
      host33Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 21045)) state)
      host33Checkpoint0 = host33Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host33_chunk0]
  rw [host33_chunk1]
  rw [host33_chunk2]
  rw [host33_chunk3]
  rw [host33_chunk4]
  rw [host33_chunk5]

end Erdos128.C4Certificate
