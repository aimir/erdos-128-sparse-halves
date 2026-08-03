import Erdos128.C4Certificate.HostCheckpoints.Host36Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host36_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 23217))
      host36Checkpoint0 = host36Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
