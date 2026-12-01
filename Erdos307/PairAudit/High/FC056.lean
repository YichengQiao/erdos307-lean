import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b294_80 : segment (row 294) 80 16=true := by decide +kernel
theorem b294_96 : segment (row 294) 96 16=true := by decide +kernel
theorem b294_112 : segment (row 294) 112 14=true := by decide +kernel

end PairBits.High.Registry.Fast
