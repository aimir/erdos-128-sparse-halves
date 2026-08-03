import Erdos128.C4Certificate.HostCheckpoints.Host3Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host3_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 96))
      host3Checkpoint3 = host3Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
