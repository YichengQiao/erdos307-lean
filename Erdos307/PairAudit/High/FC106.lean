import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b515_0 : segment (row 515) 0 7=true := by decide +kernel
theorem b516_0 : segment (row 516) 0 1=true := by decide +kernel
theorem b517_0 : segment (row 517) 0 16=true := by decide +kernel
theorem b517_16 : segment (row 517) 16 16=true := by decide +kernel
theorem b517_32 : segment (row 517) 32 5=true := by decide +kernel

end PairBits.High.Registry.Fast
