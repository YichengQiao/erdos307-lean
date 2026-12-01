import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b187_0 : segment (row 187) 0 16=true := by decide +kernel
theorem b188_0 : segment (row 188) 0 1=true := by decide +kernel
theorem b189_0 : segment (row 189) 0 2=true := by decide +kernel
theorem b190_0 : segment (row 190) 0 16=true := by decide +kernel

end PairBits.High.Registry.Fast
