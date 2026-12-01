import Erdos307.PairAudit.Low.Data
namespace PairBits.Low.Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 131072
theorem group11 : rangeOK heads ranks keys 55000 5000 = true := by decide +kernel
end PairBits.Low.Fixed
