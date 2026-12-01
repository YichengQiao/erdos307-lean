import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b641_112 : segment (row 641) 112 16=true := by decide +kernel
theorem b641_128 : segment (row 641) 128 16=true := by decide +kernel
theorem b641_144 : segment (row 641) 144 16=true := by decide +kernel

end PairBits.High.Registry.Fast
