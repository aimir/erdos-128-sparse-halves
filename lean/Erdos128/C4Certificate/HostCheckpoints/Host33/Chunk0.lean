import Erdos128.C4Certificate.HostCheckpoints.Host33Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host33_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 21045))
      host33Checkpoint0 = host33Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
