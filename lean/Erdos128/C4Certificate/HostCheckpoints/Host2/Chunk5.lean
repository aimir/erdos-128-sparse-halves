import Erdos128.C4Certificate.HostCheckpoints.Host2Data
import Erdos128.C4Certificate.OrderChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host2_chunk5 :
    orderChunk5.foldl
      (addFastOrderMoments (maskOfNat 16388))
      host2Checkpoint5 = host2Checkpoint6 := by
  rfl

end Erdos128.C4Certificate
