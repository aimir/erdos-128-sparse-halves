import Erdos128.C4Certificate.HostCheckpoints.Host9Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host9_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 10512))
      host9Checkpoint2 = host9Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
