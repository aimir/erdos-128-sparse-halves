import Erdos128.C4Certificate.HostCheckpoints.Host37Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host37_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 23221))
      host37Checkpoint2 = host37Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
