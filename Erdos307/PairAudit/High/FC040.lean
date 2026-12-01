import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b194_0 : segment (row 194) 0 16=true := by decide +kernel
theorem b194_16 : segment (row 194) 16 16=true := by decide +kernel
theorem b194_32 : segment (row 194) 32 16=true := by decide +kernel

end PairBits.High.Registry.Fast
