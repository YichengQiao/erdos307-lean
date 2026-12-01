import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b680_80 : segment (row 680) 80 1=true := by decide +kernel
theorem b681_0 : segment (row 681) 0 1=true := by decide +kernel
theorem b682_0 : segment (row 682) 0 3=true := by decide +kernel
theorem b683_0 : segment (row 683) 0 1=true := by decide +kernel
theorem b684_0 : segment (row 684) 0 14=true := by decide +kernel
theorem b685_0 : segment (row 685) 0 2=true := by decide +kernel
theorem b686_0 : segment (row 686) 0 3=true := by decide +kernel
theorem b687_0 : segment (row 687) 0 16=true := by decide +kernel

end PairBits.High.Registry.Fast
