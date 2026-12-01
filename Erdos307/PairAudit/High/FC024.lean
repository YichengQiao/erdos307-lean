import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b111_0 : segment (row 111) 0 3=true := by decide +kernel
theorem b112_0 : segment (row 112) 0 10=true := by decide +kernel
theorem b113_0 : segment (row 113) 0 16=true := by decide +kernel
theorem b113_16 : segment (row 113) 16 16=true := by decide +kernel

end PairBits.High.Registry.Fast
