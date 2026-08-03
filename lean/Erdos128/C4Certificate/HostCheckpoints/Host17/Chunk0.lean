import Erdos128.C4Certificate.HostCheckpoints.Host17Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host17_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 26896))
      host17Checkpoint0 = host17Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
