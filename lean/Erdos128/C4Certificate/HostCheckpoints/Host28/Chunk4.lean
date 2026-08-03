import Erdos128.C4Certificate.HostCheckpoints.Host28Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host28_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 1752))
      host28Checkpoint4 = host28Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
