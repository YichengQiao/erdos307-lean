import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b120_112 : segment (row 120) 112 12=true := by decide +kernel
theorem b121_0 : segment (row 121) 0 16=true := by decide +kernel
theorem b121_16 : segment (row 121) 16 16=true := by decide +kernel

end PairBits.High.Registry.Fast
