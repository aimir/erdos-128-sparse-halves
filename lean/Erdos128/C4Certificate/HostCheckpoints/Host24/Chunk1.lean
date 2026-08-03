import Erdos128.C4Certificate.HostCheckpoints.Host24Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host24_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 1731))
      host24Checkpoint1 = host24Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
