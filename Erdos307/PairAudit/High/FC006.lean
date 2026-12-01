import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b031_64 : segment (row 31) 64 16=true := by decide +kernel
theorem b031_80 : segment (row 31) 80 6=true := by decide +kernel
theorem b032_0 : segment (row 32) 0 2=true := by decide +kernel
theorem b033_0 : segment (row 33) 0 16=true := by decide +kernel

end PairBits.High.Registry.Fast
