import Erdos128.C4Certificate.HostCheckpoints.Host34Data
import Erdos128.C4Certificate.OrderChunks.Chunk0

namespace Erdos128.C4Certificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem host34_chunk0 :
    orderChunk0.foldl
      (addFastOrderMoments (maskOfNat 12857))
      host34Checkpoint0 = host34Checkpoint1 := by
  rfl

end Erdos128.C4Certificate
