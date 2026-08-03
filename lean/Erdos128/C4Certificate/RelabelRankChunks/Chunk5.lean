import Erdos128.C4Certificate.OrderChunks.Chunk5
import Erdos128.C4Certificate.RelabelRankDefs

namespace Erdos128.C4Certificate

set_option maxRecDepth 100000 in
theorem orderChunk5_map_orderLehmerCode :
    orderChunk5.map orderLehmerCode = List.range' 600 120 := by
  rfl

end Erdos128.C4Certificate
