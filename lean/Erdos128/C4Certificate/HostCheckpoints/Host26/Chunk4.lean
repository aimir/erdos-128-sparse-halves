import Erdos128.C4Certificate.HostCheckpoints.Host26Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host26_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 8302))
      host26Checkpoint4 = host26Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
