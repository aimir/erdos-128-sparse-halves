import Erdos128.C4Certificate.OrderChunks.Chunk3
import Erdos128.C4Certificate.RelabelRankDefs

namespace Erdos128.C4Certificate

set_option maxRecDepth 100000 in
theorem orderChunk3_map_orderLehmerCode :
    orderChunk3.map orderLehmerCode = List.range' 360 120 := by
  rfl

end Erdos128.C4Certificate
