import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b113_32 : segment (row 113) 32 16=true := by decide +kernel
theorem b113_48 : segment (row 113) 48 16=true := by decide +kernel
theorem b113_64 : segment (row 113) 64 16=true := by decide +kernel

end PairBits.High.Registry.Fast
