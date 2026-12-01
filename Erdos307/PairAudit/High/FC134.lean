import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b665_0 : segment (row 665) 0 12=true := by decide +kernel
theorem b666_0 : segment (row 666) 0 1=true := by decide +kernel
theorem b667_0 : segment (row 667) 0 16=true := by decide +kernel
theorem b667_16 : segment (row 667) 16 16=true := by decide +kernel

end PairBits.High.Registry.Fast
