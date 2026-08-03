import Erdos128.C4Certificate.HostCheckpoints.Host22Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host22_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 21009))
      host22Checkpoint1 = host22Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
