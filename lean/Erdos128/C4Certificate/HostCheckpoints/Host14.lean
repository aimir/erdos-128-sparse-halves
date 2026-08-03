import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host14.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host14.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host14.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host14.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host14.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host14.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host14Checkpoint :
    fastMomentTables (maskOfNat 8266) =
      host14Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 8266)) state)
      host14Checkpoint0 = host14Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host14_chunk0]
  rw [host14_chunk1]
  rw [host14_chunk2]
  rw [host14_chunk3]
  rw [host14_chunk4]
  rw [host14_chunk5]

end Erdos128.C4Certificate
