import Erdos128.C4Certificate.HostCheckpoints.Host32Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host32_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 26850))
      host32Checkpoint1 = host32Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
