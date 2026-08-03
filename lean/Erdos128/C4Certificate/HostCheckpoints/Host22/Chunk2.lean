import Erdos128.C4Certificate.HostCheckpoints.Host22Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host22_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 21009))
      host22Checkpoint2 = host22Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
