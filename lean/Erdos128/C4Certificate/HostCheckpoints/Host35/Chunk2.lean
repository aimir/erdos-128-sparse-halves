import Erdos128.C4Certificate.HostCheckpoints.Host35Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host35_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 15768))
      host35Checkpoint2 = host35Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
