import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b696_288 : segment (row 696) 288 16=true := by decide +kernel
theorem b696_304 : segment (row 696) 304 16=true := by decide +kernel
theorem b696_320 : segment (row 696) 320 16=true := by decide +kernel

end PairBits.High.Registry.Fast
