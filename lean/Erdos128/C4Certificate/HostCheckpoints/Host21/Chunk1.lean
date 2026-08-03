import Erdos128.C4Certificate.HostCheckpoints.Host21Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host21_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 4696))
      host21Checkpoint1 = host21Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
