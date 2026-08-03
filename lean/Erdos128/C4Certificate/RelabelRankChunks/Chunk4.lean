import Erdos128.C4Certificate.OrderChunks.Chunk4
import Erdos128.C4Certificate.RelabelRankDefs

namespace Erdos128.C4Certificate

set_option maxRecDepth 100000 in
theorem orderChunk4_map_orderLehmerCode :
    orderChunk4.map orderLehmerCode = List.range' 480 120 := by
  rfl

end Erdos128.C4Certificate
