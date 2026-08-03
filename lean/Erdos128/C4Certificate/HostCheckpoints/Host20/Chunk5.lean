import Erdos128.C4Certificate.HostCheckpoints.Host20Data
import Erdos128.C4Certificate.OrderChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host20_chunk5 :
    orderChunk5.foldl
      (addFastOrderMoments (maskOfNat 9313))
      host20Checkpoint5 = host20Checkpoint6 := by
  rfl

end Erdos128.C4Certificate
