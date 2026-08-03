import Erdos128.C4Certificate.HostCheckpoints.Host27Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host27_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 15426))
      host27Checkpoint4 = host27Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
