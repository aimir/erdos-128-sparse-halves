import Erdos128.C4Certificate.HostCheckpoints.Host23Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host23_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 24620))
      host23Checkpoint2 = host23Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
