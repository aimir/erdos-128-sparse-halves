import Erdos128.C4Certificate.HostCheckpoints.Host1Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host1_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 16384))
      host1Checkpoint1 = host1Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
