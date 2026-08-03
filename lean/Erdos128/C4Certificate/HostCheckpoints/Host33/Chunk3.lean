import Erdos128.C4Certificate.HostCheckpoints.Host33Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host33_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 21045))
      host33Checkpoint3 = host33Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
