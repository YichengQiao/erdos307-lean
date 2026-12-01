import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b239_80 : segment (row 239) 80 1=true := by decide +kernel
theorem b240_0 : segment (row 240) 0 2=true := by decide +kernel
theorem b241_0 : segment (row 241) 0 16=true := by decide +kernel
theorem b241_16 : segment (row 241) 16 16=true := by decide +kernel

end PairBits.High.Registry.Fast
