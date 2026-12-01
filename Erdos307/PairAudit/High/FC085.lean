import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b434_16 : segment (row 434) 16 16=true := by decide +kernel
theorem b434_32 : segment (row 434) 32 16=true := by decide +kernel
theorem b434_48 : segment (row 434) 48 4=true := by decide +kernel
theorem b435_0 : segment (row 435) 0 4=true := by decide +kernel
theorem b436_0 : segment (row 436) 0 3=true := by decide +kernel
theorem b437_0 : segment (row 437) 0 1=true := by decide +kernel
theorem b438_0 : segment (row 438) 0 1=true := by decide +kernel
theorem b439_0 : segment (row 439) 0 3=true := by decide +kernel

end PairBits.High.Registry.Fast
