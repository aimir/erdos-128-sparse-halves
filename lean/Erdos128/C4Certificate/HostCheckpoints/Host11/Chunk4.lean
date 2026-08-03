import Erdos128.C4Certificate.HostCheckpoints.Host11Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host11_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 8290))
      host11Checkpoint4 = host11Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
