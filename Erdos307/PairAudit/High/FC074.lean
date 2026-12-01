import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b381_128 : segment (row 381) 128 16=true := by decide +kernel
theorem b381_144 : segment (row 381) 144 16=true := by decide +kernel
theorem b381_160 : segment (row 381) 160 16=true := by decide +kernel

end PairBits.High.Registry.Fast
