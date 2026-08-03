import Erdos128.C4Certificate.HostCheckpoints.Host6Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host6_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 6400))
      host6Checkpoint3 = host6Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
