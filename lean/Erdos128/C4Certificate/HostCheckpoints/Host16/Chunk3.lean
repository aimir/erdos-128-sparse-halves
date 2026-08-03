import Erdos128.C4Certificate.HostCheckpoints.Host16Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host16_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 4649))
      host16Checkpoint3 = host16Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
