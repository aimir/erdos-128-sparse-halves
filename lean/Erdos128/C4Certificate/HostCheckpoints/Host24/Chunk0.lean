import Erdos128.C4Certificate.HostCheckpoints.Host24Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host24_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 1731))
      host24Checkpoint0 = host24Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
