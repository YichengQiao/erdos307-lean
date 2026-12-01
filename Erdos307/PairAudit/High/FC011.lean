import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b043_144 : segment (row 43) 144 16=true := by decide +kernel
theorem b043_160 : segment (row 43) 160 16=true := by decide +kernel
theorem b043_176 : segment (row 43) 176 16=true := by decide +kernel

end PairBits.High.Registry.Fast
