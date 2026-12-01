import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b641_400 : segment (row 641) 400 16=true := by decide +kernel
theorem b641_416 : segment (row 641) 416 16=true := by decide +kernel
theorem b641_432 : segment (row 641) 432 16=true := by decide +kernel

end PairBits.High.Registry.Fast
