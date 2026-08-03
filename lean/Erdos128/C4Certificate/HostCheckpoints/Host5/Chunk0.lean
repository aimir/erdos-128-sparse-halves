import Erdos128.C4Certificate.HostCheckpoints.Host5Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host5_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 20496))
      host5Checkpoint0 = host5Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
