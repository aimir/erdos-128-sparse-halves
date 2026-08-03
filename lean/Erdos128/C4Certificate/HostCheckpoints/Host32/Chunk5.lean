import Erdos128.C4Certificate.HostCheckpoints.Host32Data
import Erdos128.C4Certificate.OrderChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host32_chunk5 :
    orderChunk5.foldl
      (addFastOrderMoments (maskOfNat 26850))
      host32Checkpoint5 = host32Checkpoint6 := by
  rfl

end Erdos128.C4Certificate
