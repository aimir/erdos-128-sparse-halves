import Erdos128.C4Certificate.HostCheckpoints.Host21Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host21_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 4696))
      host21Checkpoint4 = host21Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
