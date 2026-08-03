import Erdos128.C4Certificate.HostCheckpoints.Host37Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host37_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 23221))
      host37Checkpoint3 = host37Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
