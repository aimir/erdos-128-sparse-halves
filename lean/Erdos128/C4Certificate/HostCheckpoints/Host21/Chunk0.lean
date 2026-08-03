import Erdos128.C4Certificate.HostCheckpoints.Host21Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host21_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 4696))
      host21Checkpoint0 = host21Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
