import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b190_112 : segment (row 190) 112 16=true := by decide +kernel
theorem b190_128 : segment (row 190) 128 16=true := by decide +kernel
theorem b190_144 : segment (row 190) 144 16=true := by decide +kernel

end PairBits.High.Registry.Fast
