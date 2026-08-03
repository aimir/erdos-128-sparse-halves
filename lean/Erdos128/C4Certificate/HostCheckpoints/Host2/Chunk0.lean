import Erdos128.C4Certificate.HostCheckpoints.Host2Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host2_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 16388))
      host2Checkpoint0 = host2Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
