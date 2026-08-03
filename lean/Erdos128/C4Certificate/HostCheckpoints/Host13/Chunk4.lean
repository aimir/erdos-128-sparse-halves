import Erdos128.C4Certificate.HostCheckpoints.Host13Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host13_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 20528))
      host13Checkpoint4 = host13Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
