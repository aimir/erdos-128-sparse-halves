import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host30.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host30.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host30.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host30.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host30.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host30.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host30Checkpoint :
    fastMomentTables (maskOfNat 21041) =
      host30Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 21041)) state)
      host30Checkpoint0 = host30Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host30_chunk0]
  rw [host30_chunk1]
  rw [host30_chunk2]
  rw [host30_chunk3]
  rw [host30_chunk4]
  rw [host30_chunk5]

end Erdos128.C4Certificate
