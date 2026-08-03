import Erdos128.C4Certificate.HostCheckpoints.Host7Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host7_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 16420))
      host7Checkpoint2 = host7Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
