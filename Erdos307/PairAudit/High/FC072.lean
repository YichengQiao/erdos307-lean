import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b381_32 : segment (row 381) 32 16=true := by decide +kernel
theorem b381_48 : segment (row 381) 48 16=true := by decide +kernel
theorem b381_64 : segment (row 381) 64 16=true := by decide +kernel

end PairBits.High.Registry.Fast
