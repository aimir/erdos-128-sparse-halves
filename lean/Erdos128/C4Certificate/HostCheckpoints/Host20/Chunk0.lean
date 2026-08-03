import Erdos128.C4Certificate.HostCheckpoints.Host20Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host20_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 9313))
      host20Checkpoint0 = host20Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
