import Erdos128.C4Certificate.HostCheckpoints.Host20Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host20_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 9313))
      host20Checkpoint4 = host20Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
