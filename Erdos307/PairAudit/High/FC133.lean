import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b660_0 : segment (row 660) 0 7=true := by decide +kernel
theorem b661_0 : segment (row 661) 0 3=true := by decide +kernel
theorem b662_0 : segment (row 662) 0 9=true := by decide +kernel
theorem b663_0 : segment (row 663) 0 16=true := by decide +kernel
theorem b663_16 : segment (row 663) 16 5=true := by decide +kernel
theorem b664_0 : segment (row 664) 0 2=true := by decide +kernel

end PairBits.High.Registry.Fast
