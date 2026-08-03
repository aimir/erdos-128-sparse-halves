import Erdos128.C4Certificate.OrderChunks.Chunk0
import Erdos128.C4Certificate.RelabelRankDefs

namespace Erdos128.C4Certificate

set_option maxRecDepth 100000 in
theorem orderChunk0_map_orderLehmerCode :
    orderChunk0.map orderLehmerCode = List.range' 0 120 := by
  rfl

end Erdos128.C4Certificate
