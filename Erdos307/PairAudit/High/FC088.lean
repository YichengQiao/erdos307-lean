import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b460_0 : segment (row 460) 0 3=true := by decide +kernel
theorem b461_0 : segment (row 461) 0 1=true := by decide +kernel
theorem b462_0 : segment (row 462) 0 1=true := by decide +kernel
theorem b463_0 : segment (row 463) 0 16=true := by decide +kernel
theorem b463_16 : segment (row 463) 16 16=true := by decide +kernel
theorem b463_32 : segment (row 463) 32 4=true := by decide +kernel
theorem b464_0 : segment (row 464) 0 1=true := by decide +kernel
theorem b465_0 : segment (row 465) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
