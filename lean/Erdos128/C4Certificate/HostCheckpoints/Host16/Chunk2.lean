import Erdos128.C4Certificate.HostCheckpoints.Host16Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host16_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 4649))
      host16Checkpoint2 = host16Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
