import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b530_0 : segment (row 530) 0 2=true := by decide +kernel
theorem b531_0 : segment (row 531) 0 16=true := by decide +kernel
theorem b531_16 : segment (row 531) 16 5=true := by decide +kernel
theorem b532_0 : segment (row 532) 0 10=true := by decide +kernel
theorem b533_0 : segment (row 533) 0 14=true := by decide +kernel

end PairBits.High.Registry.Fast
