import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b467_80 : segment (row 467) 80 16=true := by decide +kernel
theorem b467_96 : segment (row 467) 96 16=true := by decide +kernel
theorem b467_112 : segment (row 467) 112 16=true := by decide +kernel

end PairBits.High.Registry.Fast
