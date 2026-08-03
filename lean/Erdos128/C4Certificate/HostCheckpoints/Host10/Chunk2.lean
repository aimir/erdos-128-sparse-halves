import Erdos128.C4Certificate.HostCheckpoints.Host10Data
import Erdos128.C4Certificate.OrderChunks.Chunk2

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host10_chunk2 :
    orderChunk2.foldl
      (addFastOrderMoments (maskOfNat 4680))
      host10Checkpoint2 = host10Checkpoint3 := by
  rfl

end Erdos128.C4Certificate
