import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b474_80 : segment (row 474) 80 13=true := by decide +kernel
theorem b475_0 : segment (row 475) 0 16=true := by decide +kernel
theorem b475_16 : segment (row 475) 16 5=true := by decide +kernel

end PairBits.High.Registry.Fast
