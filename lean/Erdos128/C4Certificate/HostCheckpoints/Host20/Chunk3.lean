import Erdos128.C4Certificate.HostCheckpoints.Host20Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host20_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 9313))
      host20Checkpoint3 = host20Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
