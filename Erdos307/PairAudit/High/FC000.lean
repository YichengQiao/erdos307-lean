import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b000_0 : segment (row 0) 0 2=true := by decide +kernel
theorem b001_0 : segment (row 1) 0 3=true := by decide +kernel
theorem b002_0 : segment (row 2) 0 7=true := by decide +kernel
theorem b003_0 : segment (row 3) 0 1=true := by decide +kernel
theorem b004_0 : segment (row 4) 0 1=true := by decide +kernel
theorem b005_0 : segment (row 5) 0 6=true := by decide +kernel
theorem b006_0 : segment (row 6) 0 1=true := by decide +kernel
theorem b007_0 : segment (row 7) 0 4=true := by decide +kernel
theorem b008_0 : segment (row 8) 0 7=true := by decide +kernel
theorem b009_0 : segment (row 9) 0 16=true := by decide +kernel

end PairBits.High.Registry.Fast
