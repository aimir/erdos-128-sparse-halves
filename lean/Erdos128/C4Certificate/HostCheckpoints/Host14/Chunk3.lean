import Erdos128.C4Certificate.HostCheckpoints.Host14Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host14_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 8266))
      host14Checkpoint3 = host14Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
