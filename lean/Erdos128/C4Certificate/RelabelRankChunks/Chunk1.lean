import Erdos128.C4Certificate.OrderChunks.Chunk1
import Erdos128.C4Certificate.RelabelRankDefs

namespace Erdos128.C4Certificate

set_option maxRecDepth 100000 in
theorem orderChunk1_map_orderLehmerCode :
    orderChunk1.map orderLehmerCode = List.range' 120 120 := by
  rfl

end Erdos128.C4Certificate
