import Erdos128.C4Certificate.HostCheckpoints.Host10Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host10_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 4680))
      host10Checkpoint1 = host10Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
