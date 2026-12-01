import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b602_0 : segment (row 602) 0 4=true := by decide +kernel
theorem b603_0 : segment (row 603) 0 2=true := by decide +kernel
theorem b604_0 : segment (row 604) 0 1=true := by decide +kernel
theorem b605_0 : segment (row 605) 0 16=true := by decide +kernel
theorem b605_16 : segment (row 605) 16 16=true := by decide +kernel
theorem b605_32 : segment (row 605) 32 4=true := by decide +kernel
theorem b606_0 : segment (row 606) 0 1=true := by decide +kernel
theorem b607_0 : segment (row 607) 0 2=true := by decide +kernel
theorem b608_0 : segment (row 608) 0 1=true := by decide +kernel
theorem b609_0 : segment (row 609) 0 1=true := by decide +kernel

end PairBits.High.Registry.Fast
