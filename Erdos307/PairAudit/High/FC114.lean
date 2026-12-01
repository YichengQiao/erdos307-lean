import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b578_0 : segment (row 578) 0 6=true := by decide +kernel
theorem b579_0 : segment (row 579) 0 1=true := by decide +kernel
theorem b580_0 : segment (row 580) 0 1=true := by decide +kernel
theorem b581_0 : segment (row 581) 0 16=true := by decide +kernel
theorem b581_16 : segment (row 581) 16 16=true := by decide +kernel
theorem b581_32 : segment (row 581) 32 8=true := by decide +kernel

end PairBits.High.Registry.Fast
