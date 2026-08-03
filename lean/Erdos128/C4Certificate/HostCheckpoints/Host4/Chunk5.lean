import Erdos128.C4Certificate.HostCheckpoints.Host4Data
import Erdos128.C4Certificate.OrderChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host4_chunk5 :
    orderChunk5.foldl
      (addFastOrderMoments (maskOfNat 28))
      host4Checkpoint5 = host4Checkpoint6 := by
  rfl

end Erdos128.C4Certificate
