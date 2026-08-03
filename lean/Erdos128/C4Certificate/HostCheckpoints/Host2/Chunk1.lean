import Erdos128.C4Certificate.HostCheckpoints.Host2Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host2_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 16388))
      host2Checkpoint1 = host2Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
