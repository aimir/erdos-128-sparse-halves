import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host13.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host13.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host13.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host13.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host13.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host13.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host13Checkpoint :
    fastMomentTables (maskOfNat 20528) =
      host13Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 20528)) state)
      host13Checkpoint0 = host13Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host13_chunk0]
  rw [host13_chunk1]
  rw [host13_chunk2]
  rw [host13_chunk3]
  rw [host13_chunk4]
  rw [host13_chunk5]

end Erdos128.C4Certificate
