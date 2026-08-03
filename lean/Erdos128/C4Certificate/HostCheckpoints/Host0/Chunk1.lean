import Erdos128.C4Certificate.HostCheckpoints.Host0Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host0_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 0))
      host0Checkpoint1 = host0Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
