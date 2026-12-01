module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2780F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime292157 : Nat.Prime 292157 := by norm_num

public theorem primeLeaf : Nat.Prime 292157 := ecPrime292157

end TailCertificate.DNew.P2780F0

public theorem TailCertificate.DNew.prime_292157 : Nat.Prime 292157 := TailCertificate.DNew.P2780F0.primeLeaf

#print axioms TailCertificate.DNew.prime_292157


namespace TailCertificate.DNew.P2780F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime4749013 : Nat.Prime 4749013 := by
  refine fastPratt 4749013 5 23 [2, 2, 3, 3, 19, 53, 131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime53 | exact ecPrime131

public theorem primeLeaf : Nat.Prime 4749013 := ecPrime4749013

end TailCertificate.DNew.P2780F1

public theorem TailCertificate.DNew.prime_4749013 : Nat.Prime 4749013 := TailCertificate.DNew.P2780F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4749013


namespace TailCertificate.DNew.P2780F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime5641 : Nat.Prime 5641 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3911 : Nat.Prime 3911 := by norm_num

private theorem ecPrime8760641 : Nat.Prime 8760641 := by
  refine fastPratt 8760641 3 24 [2, 2, 2, 2, 2, 2, 5, 7, 3911] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime3911

private theorem ecPrime42500147257661 : Nat.Prime 42500147257661 := by
  refine fastPratt 42500147257661 2 46 [2, 2, 5, 43, 5641, 8760641] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime43 | exact ecPrime5641 | exact ecPrime8760641

private theorem ecPrime1105003828699187 : Nat.Prime 1105003828699187 := by
  refine fastPratt 1105003828699187 2 50 [2, 13, 42500147257661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime42500147257661

public theorem primeLeaf : Nat.Prime 1105003828699187 := ecPrime1105003828699187

end TailCertificate.DNew.P2780F2

public theorem TailCertificate.DNew.prime_1105003828699187 : Nat.Prime 1105003828699187 := TailCertificate.DNew.P2780F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1105003828699187


namespace TailCertificate.DNew.P2780F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime4495591 : Nat.Prime 4495591 := by
  refine fastPratt 4495591 6 23 [2, 3, 3, 5, 11, 19, 239] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime19 | exact ecPrime239

private theorem ecPrime21207271531438414789 : Nat.Prime 21207271531438414789 := by
  refine blsCheck 21207271531438414789 6836926827787418601 53947092 53901077 7286 53901076 26 [2, 2, 3, 4495591] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4495591

public theorem primeLeaf : Nat.Prime 21207271531438414789 := ecPrime21207271531438414789

end TailCertificate.DNew.P2780F3

public theorem TailCertificate.DNew.prime_21207271531438414789 : Nat.Prime 21207271531438414789 := TailCertificate.DNew.P2780F3.primeLeaf

#print axioms TailCertificate.DNew.prime_21207271531438414789


namespace TailCertificate.DNew.P2780F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime74047 : Nat.Prime 74047 := by norm_num

private theorem ecPrime7247 : Nat.Prime 7247 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime857 : Nat.Prime 857 := by norm_num

private theorem ecPrime5851597 : Nat.Prime 5851597 := by
  refine fastPratt 5851597 2 23 [2, 2, 3, 569, 857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime569 | exact ecPrime857

private theorem ecPrime84813046919 : Nat.Prime 84813046919 := by
  refine fastPratt 84813046919 23 37 [2, 7247, 5851597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7247 | exact ecPrime5851597

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3529 : Nat.Prime 3529 := by norm_num

private theorem ecPrime4691 : Nat.Prime 4691 := by norm_num

private theorem ecPrime36451 : Nat.Prime 36451 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime2985551 : Nat.Prime 2985551 := by
  refine fastPratt 2985551 7 22 [2, 5, 5, 29, 29, 71] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime71

private theorem ecPrime119831732738416774348684956062470427987047948965781 : Nat.Prime 119831732738416774348684956062470427987047948965781 := by
  refine blsCheck 119831732738416774348684956062470427987047948965781 64655840208859237050621669299243900254209113700277 108094173024345902340 75809350033644942697 10255746383 75809350033644942696 67 [2, 2, 3, 5, 3529, 4691, 36451, 2985551] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime3529 | exact ecPrime4691 | exact ecPrime36451 | exact ecPrime2985551

private theorem ecPrime19566597915772580212549959512547307583292022951248916471399794855059 : Nat.Prime 19566597915772580212549959512547307583292022951248916471399794855059 := by
  refine fastPratt 19566597915772580212549959512547307583292022951248916471399794855059 2 224 [2, 13, 74047, 84813046919, 119831732738416774348684956062470427987047948965781] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime74047 | exact ecPrime84813046919 | exact ecPrime119831732738416774348684956062470427987047948965781

public theorem primeLeaf : Nat.Prime 19566597915772580212549959512547307583292022951248916471399794855059 := ecPrime19566597915772580212549959512547307583292022951248916471399794855059

end TailCertificate.DNew.P2780F4

public theorem TailCertificate.DNew.prime_19566597915772580212549959512547307583292022951248916471399794855059 : Nat.Prime 19566597915772580212549959512547307583292022951248916471399794855059 := TailCertificate.DNew.P2780F4.primeLeaf

#print axioms TailCertificate.DNew.prime_19566597915772580212549959512547307583292022951248916471399794855059

