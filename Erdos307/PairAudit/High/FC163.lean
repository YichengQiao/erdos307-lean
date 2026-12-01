import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b733_16 : segment (row 733) 16 16=true := by decide +kernel
theorem b733_32 : segment (row 733) 32 1=true := by decide +kernel
theorem b734_0 : segment (row 734) 0 16=true := by decide +kernel
theorem b735_0 : segment (row 735) 0 2=true := by decide +kernel
theorem b736_0 : segment (row 736) 0 1=true := by decide +kernel
theorem b737_0 : segment (row 737) 0 3=true := by decide +kernel
theorem b738_0 : segment (row 738) 0 4=true := by decide +kernel
theorem b739_0 : segment (row 739) 0 3=true := by decide +kernel
theorem b740_0 : segment (row 740) 0 1=true := by decide +kernel
theorem b741_0 : segment (row 741) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
