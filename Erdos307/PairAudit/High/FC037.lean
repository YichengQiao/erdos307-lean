import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b190_64 : segment (row 190) 64 16=true := by decide +kernel
theorem b190_80 : segment (row 190) 80 16=true := by decide +kernel
theorem b190_96 : segment (row 190) 96 16=true := by decide +kernel

end PairBits.High.Registry.Fast
