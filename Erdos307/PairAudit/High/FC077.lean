import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b398_0 : segment (row 398) 0 16=true := by decide +kernel
theorem b398_16 : segment (row 398) 16 7=true := by decide +kernel
theorem b399_0 : segment (row 399) 0 16=true := by decide +kernel

end PairBits.High.Registry.Fast
