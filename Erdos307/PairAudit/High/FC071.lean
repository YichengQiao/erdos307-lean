import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b378_0 : segment (row 378) 0 2=true := by decide +kernel
theorem b379_0 : segment (row 379) 0 4=true := by decide +kernel
theorem b380_0 : segment (row 380) 0 8=true := by decide +kernel
theorem b381_0 : segment (row 381) 0 16=true := by decide +kernel
theorem b381_16 : segment (row 381) 16 16=true := by decide +kernel

end PairBits.High.Registry.Fast
