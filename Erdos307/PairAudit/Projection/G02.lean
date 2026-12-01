import Erdos307.PairAudit.Projection.Data
namespace PairBits.Projection
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem group02 : rowsOK table 32 16 = true := by decide +kernel
end PairBits.Projection
