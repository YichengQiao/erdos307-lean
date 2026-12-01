import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b399_208 : segment (row 399) 208 16=true := by decide +kernel
theorem b399_224 : segment (row 399) 224 16=true := by decide +kernel
theorem b399_240 : segment (row 399) 240 16=true := by decide +kernel

end PairBits.High.Registry.Fast
