import Erdos128.C4Certificate.HostCheckpoints.Host24Data
import Erdos128.C4Certificate.OrderChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host24_chunk5 :
    orderChunk5.foldl
      (addFastOrderMoments (maskOfNat 1731))
      host24Checkpoint5 = host24Checkpoint6 := by
  rfl

end Erdos128.C4Certificate
