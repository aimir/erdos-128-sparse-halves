import Erdos128.C4Certificate.HostCheckpoints.Host33Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host33_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 21045))
      host33Checkpoint4 = host33Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
