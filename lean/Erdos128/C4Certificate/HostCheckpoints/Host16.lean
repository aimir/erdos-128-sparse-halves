import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host16.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host16.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host16.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host16.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host16.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host16.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host16Checkpoint :
    fastMomentTables (maskOfNat 4649) =
      host16Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 4649)) state)
      host16Checkpoint0 = host16Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host16_chunk0]
  rw [host16_chunk1]
  rw [host16_chunk2]
  rw [host16_chunk3]
  rw [host16_chunk4]
  rw [host16_chunk5]

end Erdos128.C4Certificate
