import Erdos128.C4Certificate.HostCheckpoints.Host27Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host27_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 15426))
      host27Checkpoint3 = host27Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
