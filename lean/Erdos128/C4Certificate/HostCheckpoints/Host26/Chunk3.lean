import Erdos128.C4Certificate.HostCheckpoints.Host26Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host26_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 8302))
      host26Checkpoint3 = host26Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
