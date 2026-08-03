import Erdos128.C4Certificate.FastMoments
import Erdos128.C4Certificate.HostCheckpoints.Host34.Chunk0
import Erdos128.C4Certificate.HostCheckpoints.Host34.Chunk1
import Erdos128.C4Certificate.HostCheckpoints.Host34.Chunk2
import Erdos128.C4Certificate.HostCheckpoints.Host34.Chunk3
import Erdos128.C4Certificate.HostCheckpoints.Host34.Chunk4
import Erdos128.C4Certificate.HostCheckpoints.Host34.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 1000000 in
theorem fastMomentTables_eq_host34Checkpoint :
    fastMomentTables (maskOfNat 12857) =
      host34Checkpoint6 := by
  unfold fastMomentTables
  rw [allOrders_eq_flatten_orderChunks, foldl_flatten_orderChunks]
  change allOrderChunks.foldl
      (fun state chunk ↦ chunk.foldl (addFastOrderMoments (maskOfNat 12857)) state)
      host34Checkpoint0 = host34Checkpoint6
  simp only [allOrderChunks, List.foldl_cons, List.foldl_nil]
  rw [host34_chunk0]
  rw [host34_chunk1]
  rw [host34_chunk2]
  rw [host34_chunk3]
  rw [host34_chunk4]
  rw [host34_chunk5]

end Erdos128.C4Certificate
