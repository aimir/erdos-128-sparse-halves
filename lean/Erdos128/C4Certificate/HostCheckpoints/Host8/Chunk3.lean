import Erdos128.C4Certificate.HostCheckpoints.Host8Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host8_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 24588))
      host8Checkpoint3 = host8Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
