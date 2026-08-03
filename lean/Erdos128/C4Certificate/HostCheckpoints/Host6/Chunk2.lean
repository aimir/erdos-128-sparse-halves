import Erdos128.C4Certificate.HostCheckpoints.Host6Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host6_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 6400))
      host6Checkpoint2 = host6Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
