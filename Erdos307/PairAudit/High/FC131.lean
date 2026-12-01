import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b649_0 : segment (row 649) 0 16=true := by decide +kernel
theorem b649_16 : segment (row 649) 16 16=true := by decide +kernel
theorem b649_32 : segment (row 649) 32 12=true := by decide +kernel

end PairBits.High.Registry.Fast
