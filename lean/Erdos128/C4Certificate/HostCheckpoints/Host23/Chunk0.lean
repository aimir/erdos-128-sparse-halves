import Erdos128.C4Certificate.HostCheckpoints.Host23Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host23_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 24620))
      host23Checkpoint0 = host23Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
