import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b399_160 : segment (row 399) 160 16=true := by decide +kernel
theorem b399_176 : segment (row 399) 176 16=true := by decide +kernel
theorem b399_192 : segment (row 399) 192 16=true := by decide +kernel

end PairBits.High.Registry.Fast
