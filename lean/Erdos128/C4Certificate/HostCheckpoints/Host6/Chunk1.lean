import Erdos128.C4Certificate.HostCheckpoints.Host6Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host6_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 6400))
      host6Checkpoint1 = host6Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
