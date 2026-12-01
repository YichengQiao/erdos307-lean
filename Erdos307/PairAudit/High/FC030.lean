import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b121_32 : segment (row 121) 32 16=true := by decide +kernel
theorem b121_48 : segment (row 121) 48 8=true := by decide +kernel
theorem b122_0 : segment (row 122) 0 2=true := by decide +kernel
theorem b123_0 : segment (row 123) 0 4=true := by decide +kernel
theorem b124_0 : segment (row 124) 0 1=true := by decide +kernel
theorem b125_0 : segment (row 125) 0 2=true := by decide +kernel
theorem b126_0 : segment (row 126) 0 3=true := by decide +kernel
theorem b127_0 : segment (row 127) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
