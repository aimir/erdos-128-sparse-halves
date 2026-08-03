import Erdos128.C4Certificate.HostCheckpoints.Host37Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host37_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 23221))
      host37Checkpoint4 = host37Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
