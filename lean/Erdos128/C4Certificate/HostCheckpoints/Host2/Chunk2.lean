import Erdos128.C4Certificate.HostCheckpoints.Host2Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host2_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 16388))
      host2Checkpoint2 = host2Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
