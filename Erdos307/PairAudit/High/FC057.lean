import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b295_0 : segment (row 295) 0 5=true := by decide +kernel
theorem b296_0 : segment (row 296) 0 1=true := by decide +kernel
theorem b297_0 : segment (row 297) 0 16=true := by decide +kernel
theorem b297_16 : segment (row 297) 16 16=true := by decide +kernel

end PairBits.High.Registry.Fast
