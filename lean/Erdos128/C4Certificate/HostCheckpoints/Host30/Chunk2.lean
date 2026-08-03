import Erdos128.C4Certificate.HostCheckpoints.Host30Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host30_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 21041))
      host30Checkpoint2 = host30Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
