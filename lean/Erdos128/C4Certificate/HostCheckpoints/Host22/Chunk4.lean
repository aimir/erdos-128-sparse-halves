import Erdos128.C4Certificate.HostCheckpoints.Host22Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host22_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 21009))
      host22Checkpoint4 = host22Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
