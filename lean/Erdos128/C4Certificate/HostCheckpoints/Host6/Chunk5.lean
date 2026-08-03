import Erdos128.C4Certificate.HostCheckpoints.Host6Data
import Erdos128.C4Certificate.OrderChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host6_chunk5 :
    orderChunk5.foldl
      (addFastOrderMoments (maskOfNat 6400))
      host6Checkpoint5 = host6Checkpoint6 := by
  rfl

end Erdos128.C4Certificate
