import Erdos128.C4Certificate.HostCheckpoints.Host29Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host29_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 4905))
      host29Checkpoint4 = host29Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
