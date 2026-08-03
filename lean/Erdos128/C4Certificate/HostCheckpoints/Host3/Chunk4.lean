import Erdos128.C4Certificate.HostCheckpoints.Host3Data
import Erdos128.C4Certificate.OrderChunks.Chunk4

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host3_chunk4 :
    orderChunk4.foldl
      (addFastOrderMoments (maskOfNat 96))
      host3Checkpoint4 = host3Checkpoint5 := by
  rfl

end Erdos128.C4Certificate
