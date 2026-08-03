import Erdos128.C4Certificate.HostCheckpoints.Host22Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host22_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 21009))
      host22Checkpoint0 = host22Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
