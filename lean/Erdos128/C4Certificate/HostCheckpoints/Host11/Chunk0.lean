import Erdos128.C4Certificate.HostCheckpoints.Host11Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host11_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 8290))
      host11Checkpoint0 = host11Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
