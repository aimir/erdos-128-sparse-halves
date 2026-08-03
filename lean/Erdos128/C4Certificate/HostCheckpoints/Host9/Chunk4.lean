import Erdos128.C4Certificate.HostCheckpoints.Host9Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host9_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 10512))
      host9Checkpoint4 = host9Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
