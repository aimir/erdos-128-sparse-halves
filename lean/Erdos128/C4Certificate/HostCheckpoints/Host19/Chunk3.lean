import Erdos128.C4Certificate.HostCheckpoints.Host19Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host19_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 12295))
      host19Checkpoint3 = host19Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
