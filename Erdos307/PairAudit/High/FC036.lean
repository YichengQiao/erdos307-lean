import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b190_16 : segment (row 190) 16 16=true := by decide +kernel
theorem b190_32 : segment (row 190) 32 16=true := by decide +kernel
theorem b190_48 : segment (row 190) 48 16=true := by decide +kernel

end PairBits.High.Registry.Fast
