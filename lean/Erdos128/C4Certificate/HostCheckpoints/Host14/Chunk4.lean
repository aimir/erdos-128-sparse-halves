import Erdos128.C4Certificate.HostCheckpoints.Host14Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host14_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 8266))
      host14Checkpoint4 = host14Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
