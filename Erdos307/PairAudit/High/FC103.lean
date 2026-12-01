import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b481_0 : segment (row 481) 0 16=true := by decide +kernel
theorem b481_16 : segment (row 481) 16 1=true := by decide +kernel
theorem b482_0 : segment (row 482) 0 2=true := by decide +kernel
theorem b483_0 : segment (row 483) 0 1=true := by decide +kernel
theorem b484_0 : segment (row 484) 0 5=true := by decide +kernel
theorem b485_0 : segment (row 485) 0 1=true := by decide +kernel
theorem b486_0 : segment (row 486) 0 16=true := by decide +kernel
theorem b486_16 : segment (row 486) 16 5=true := by decide +kernel

end PairBits.High.Registry.Fast
