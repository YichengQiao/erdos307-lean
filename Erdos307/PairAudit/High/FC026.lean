import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b113_80 : segment (row 113) 80 16=true := by decide +kernel
theorem b113_96 : segment (row 113) 96 2=true := by decide +kernel
theorem b114_0 : segment (row 114) 0 2=true := by decide +kernel
theorem b115_0 : segment (row 115) 0 2=true := by decide +kernel
theorem b116_0 : segment (row 116) 0 3=true := by decide +kernel
theorem b117_0 : segment (row 117) 0 1=true := by decide +kernel
theorem b118_0 : segment (row 118) 0 2=true := by decide +kernel
theorem b119_0 : segment (row 119) 0 1=true := by decide +kernel
theorem b120_0 : segment (row 120) 0 16=true := by decide +kernel

end PairBits.High.Registry.Fast
