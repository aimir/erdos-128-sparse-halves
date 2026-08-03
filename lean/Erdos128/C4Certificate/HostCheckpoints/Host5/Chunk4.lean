import Erdos128.C4Certificate.HostCheckpoints.Host5Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host5_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 20496))
      host5Checkpoint4 = host5Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
