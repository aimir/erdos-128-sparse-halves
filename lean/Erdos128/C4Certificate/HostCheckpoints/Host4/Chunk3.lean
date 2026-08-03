import Erdos128.C4Certificate.HostCheckpoints.Host4Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host4_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 28))
      host4Checkpoint3 = host4Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
