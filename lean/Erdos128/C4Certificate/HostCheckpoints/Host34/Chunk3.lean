import Erdos128.C4Certificate.HostCheckpoints.Host34Data
import Erdos128.C4Certificate.OrderChunks.Chunk3

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host34_chunk3 :
    orderChunk3.foldl
      (addFastOrderMoments (maskOfNat 12857))
      host34Checkpoint3 = host34Checkpoint4 := by
  rfl

end Erdos128.C4Certificate
