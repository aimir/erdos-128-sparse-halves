import Erdos128.C4Certificate.HostCheckpoints.Host16Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host16_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 4649))
      host16Checkpoint0 = host16Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
