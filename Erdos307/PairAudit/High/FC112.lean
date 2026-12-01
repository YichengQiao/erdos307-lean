import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b557_0 : segment (row 557) 0 4=true := by decide +kernel
theorem b558_0 : segment (row 558) 0 16=true := by decide +kernel
theorem b558_16 : segment (row 558) 16 10=true := by decide +kernel
theorem b559_0 : segment (row 559) 0 1=true := by decide +kernel
theorem b560_0 : segment (row 560) 0 2=true := by decide +kernel
theorem b561_0 : segment (row 561) 0 1=true := by decide +kernel
theorem b562_0 : segment (row 562) 0 14=true := by decide +kernel

end PairBits.High.Registry.Fast
