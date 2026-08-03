import Erdos128.C4Certificate.HostCheckpoints.Host11Data
import Erdos128.C4Certificate.OrderChunks.Chunk1

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host11_chunk1 :
    orderChunk1.foldl
      (addFastOrderMoments (maskOfNat 8290))
      host11Checkpoint1 = host11Checkpoint2 := by
  rfl

end Erdos128.C4Certificate
