import Erdos128.C4Certificate.HostCheckpoints.Host10Data
import Erdos128.C4Certificate.OrderChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host10_chunk5 :
    orderChunk5.foldl
      (addFastOrderMoments (maskOfNat 4680))
      host10Checkpoint5 = host10Checkpoint6 := by
  rfl

end Erdos128.C4Certificate
