import Erdos128.C4Certificate.HostCheckpoints.Host9Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host9_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 10512))
      host9Checkpoint3 = host9Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
