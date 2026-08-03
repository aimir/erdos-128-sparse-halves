import Erdos128.C4Certificate.HostCheckpoints.Host10Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host10_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 4680))
      host10Checkpoint3 = host10Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
