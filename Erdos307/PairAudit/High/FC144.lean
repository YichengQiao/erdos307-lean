import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b696_144 : segment (row 696) 144 16=true := by decide +kernel
theorem b696_160 : segment (row 696) 160 16=true := by decide +kernel
theorem b696_176 : segment (row 696) 176 16=true := by decide +kernel

end PairBits.High.Registry.Fast
