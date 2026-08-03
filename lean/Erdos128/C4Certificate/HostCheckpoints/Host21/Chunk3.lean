import Erdos128.C4Certificate.HostCheckpoints.Host21Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host21_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 4696))
      host21Checkpoint3 = host21Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
