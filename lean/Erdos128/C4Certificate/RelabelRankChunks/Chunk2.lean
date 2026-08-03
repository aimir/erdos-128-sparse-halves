import Erdos128.C4Certificate.OrderChunks.Chunk2
import Erdos128.C4Certificate.RelabelRankDefs

namespace Erdos128.C4Certificate

set_option maxRecDepth 100000 in
theorem orderChunk2_map_orderLehmerCode :
    orderChunk2.map orderLehmerCode = List.range' 240 120 := by
  rfl

end Erdos128.C4Certificate
