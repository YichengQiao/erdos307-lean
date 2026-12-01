import Erdos307.PairAudit.High.FastData

namespace PairBits.High.Registry.Fast
open PairBits.Low PairBits.Dictionary
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1048576
theorem b222_0 : segment (row 222) 0 16=true := by decide +kernel
theorem b222_16 : segment (row 222) 16 13=true := by decide +kernel
theorem b223_0 : segment (row 223) 0 2=true := by decide +kernel
theorem b224_0 : segment (row 224) 0 3=true := by decide +kernel
theorem b225_0 : segment (row 225) 0 1=true := by decide +kernel
theorem b226_0 : segment (row 226) 0 4=true := by decide +kernel
theorem b227_0 : segment (row 227) 0 1=true := by decide +kernel
theorem b228_0 : segment (row 228) 0 4=true := by decide +kernel
theorem b229_0 : segment (row 229) 0 2=true := by decide +kernel
theorem b230_0 : segment (row 230) 0 2=true := by decide +kernel

end PairBits.High.Registry.Fast
