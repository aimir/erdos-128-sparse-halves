import Erdos128.C4Certificate.Orders
import Erdos128.C4Certificate.RelabelRankChunks.Chunk0
import Erdos128.C4Certificate.RelabelRankChunks.Chunk1
import Erdos128.C4Certificate.RelabelRankChunks.Chunk2
import Erdos128.C4Certificate.RelabelRankChunks.Chunk3
import Erdos128.C4Certificate.RelabelRankChunks.Chunk4
import Erdos128.C4Certificate.RelabelRankChunks.Chunk5

namespace Erdos128.C4Certificate

set_option maxRecDepth 100000 in
theorem allOrders_map_orderLehmerCode :
    allOrders.map orderLehmerCode = List.range 720 := by
  rw [allOrders_eq_flatten_orderChunks]
  simp only [allOrderChunks, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_append]
  rw [orderChunk0_map_orderLehmerCode, orderChunk1_map_orderLehmerCode,
    orderChunk2_map_orderLehmerCode, orderChunk3_map_orderLehmerCode,
    orderChunk4_map_orderLehmerCode, orderChunk5_map_orderLehmerCode]
  rfl

theorem allOrders_nodup_via_Lehmer : allOrders.Nodup := by
  apply List.Nodup.of_map orderLehmerCode
  rw [allOrders_map_orderLehmerCode]
  exact List.nodup_range

end Erdos128.C4Certificate
