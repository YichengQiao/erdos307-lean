import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b381_176 : segment (row 381) 176 16=true := by decide +kernel
theorem b381_192 : segment (row 381) 192 1=true := by decide +kernel
theorem b382_0 : segment (row 382) 0 1=true := by decide +kernel
theorem b383_0 : segment (row 383) 0 2=true := by decide +kernel
theorem b384_0 : segment (row 384) 0 2=true := by decide +kernel
theorem b385_0 : segment (row 385) 0 1=true := by decide +kernel
theorem b386_0 : segment (row 386) 0 3=true := by decide +kernel
theorem b387_0 : segment (row 387) 0 3=true := by decide +kernel
theorem b388_0 : segment (row 388) 0 3=true := by decide +kernel
theorem b389_0 : segment (row 389) 0 1=true := by decide +kernel
theorem b390_0 : segment (row 390) 0 3=true := by decide +kernel
theorem b391_0 : segment (row 391) 0 4=true := by decide +kernel

end PairBits.High.Registry.Fast
