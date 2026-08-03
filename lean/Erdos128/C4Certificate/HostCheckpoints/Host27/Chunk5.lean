import Erdos128.C4Certificate.HostCheckpoints.Host27Data
import Erdos128.C4Certificate.OrderChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host27_chunk5 :
    orderChunk5.foldl
      (addFastOrderMoments (maskOfNat 15426))
      host27Checkpoint5 = host27Checkpoint6 := by
  rfl

end Erdos128.C4Certificate
