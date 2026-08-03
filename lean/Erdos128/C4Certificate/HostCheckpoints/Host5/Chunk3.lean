import Erdos128.C4Certificate.HostCheckpoints.Host5Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host5_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 20496))
      host5Checkpoint3 = host5Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
