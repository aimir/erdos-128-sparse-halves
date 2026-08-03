import Erdos128.C4Certificate.HostCheckpoints.Host16Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host16_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 4649))
      host16Checkpoint1 = host16Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
