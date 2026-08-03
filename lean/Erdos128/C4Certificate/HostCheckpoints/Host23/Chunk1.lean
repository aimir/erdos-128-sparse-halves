import Erdos128.C4Certificate.HostCheckpoints.Host23Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host23_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 24620))
      host23Checkpoint1 = host23Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
