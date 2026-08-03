import Erdos128.C4Certificate.HostCheckpoints.Host1Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host1_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 16384))
      host1Checkpoint3 = host1Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
