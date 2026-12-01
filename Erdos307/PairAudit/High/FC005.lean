import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b031_16 : segment (row 31) 16 16=true := by decide +kernel
theorem b031_32 : segment (row 31) 32 16=true := by decide +kernel
theorem b031_48 : segment (row 31) 48 16=true := by decide +kernel

end PairBits.High.Registry.Fast
