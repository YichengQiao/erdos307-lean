import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b120_16 : segment (row 120) 16 16=true := by decide +kernel
theorem b120_32 : segment (row 120) 32 16=true := by decide +kernel
theorem b120_48 : segment (row 120) 48 16=true := by decide +kernel

end PairBits.High.Registry.Fast
