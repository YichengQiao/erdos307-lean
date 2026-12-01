import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b641_160 : segment (row 641) 160 16=true := by decide +kernel
theorem b641_176 : segment (row 641) 176 16=true := by decide +kernel
theorem b641_192 : segment (row 641) 192 16=true := by decide +kernel

end PairBits.High.Registry.Fast
