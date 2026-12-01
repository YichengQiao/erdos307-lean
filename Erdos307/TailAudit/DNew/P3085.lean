module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3085F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime10289 : Nat.Prime 10289 := by norm_num

public theorem primeLeaf : Nat.Prime 10289 := ecPrime10289

end TailCertificate.DNew.P3085F0

public theorem TailCertificate.DNew.prime_10289 : Nat.Prime 10289 := TailCertificate.DNew.P3085F0.primeLeaf

#print axioms TailCertificate.DNew.prime_10289


namespace TailCertificate.DNew.P3085F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime16319 : Nat.Prime 16319 := by norm_num

private theorem ecPrime42451 : Nat.Prime 42451 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime307 : Nat.Prime 307 := by norm_num

private theorem ecPrime3307 : Nat.Prime 3307 := by norm_num

private theorem ecPrime24365977 : Nat.Prime 24365977 := by
  refine fastPratt 24365977 10 25 [2, 2, 2, 3, 307, 3307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime307 | exact ecPrime3307

private theorem ecPrime1350377784209841041 : Nat.Prime 1350377784209841041 := by
  refine fastPratt 1350377784209841041 3 61 [2, 2, 2, 2, 5, 16319, 42451, 24365977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime16319 | exact ecPrime42451 | exact ecPrime24365977

public theorem primeLeaf : Nat.Prime 1350377784209841041 := ecPrime1350377784209841041

end TailCertificate.DNew.P3085F1

public theorem TailCertificate.DNew.prime_1350377784209841041 : Nat.Prime 1350377784209841041 := TailCertificate.DNew.P3085F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1350377784209841041


namespace TailCertificate.DNew.P3085F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime2689 : Nat.Prime 2689 := by norm_num

private theorem ecPrime36067 : Nat.Prime 36067 := by norm_num

private theorem ecPrime45413 : Nat.Prime 45413 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime71347 : Nat.Prime 71347 := by norm_num

private theorem ecPrime2853881 : Nat.Prime 2853881 := by
  refine fastPratt 2853881 3 22 [2, 2, 2, 5, 71347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime71347

private theorem ecPrime17123287 : Nat.Prime 17123287 := by
  refine fastPratt 17123287 5 25 [2, 3, 2853881] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2853881

private theorem ecPrime126141878616883 : Nat.Prime 126141878616883 := by
  refine fastPratt 126141878616883 5 47 [2, 3, 47, 151, 173, 17123287] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime151 | exact ecPrime173 | exact ecPrime17123287

private theorem ecPrime4444575584050015761495101417 : Nat.Prime 4444575584050015761495101417 := by
  refine fastPratt 4444575584050015761495101417 3 92 [2, 2, 2, 2689, 36067, 45413, 126141878616883] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2689 | exact ecPrime36067 | exact ecPrime45413 | exact ecPrime126141878616883

public theorem primeLeaf : Nat.Prime 4444575584050015761495101417 := ecPrime4444575584050015761495101417

end TailCertificate.DNew.P3085F2

public theorem TailCertificate.DNew.prime_4444575584050015761495101417 : Nat.Prime 4444575584050015761495101417 := TailCertificate.DNew.P3085F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4444575584050015761495101417


namespace TailCertificate.DNew.P3085F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime947 : Nat.Prime 947 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime169063 : Nat.Prime 169063 := by norm_num

private theorem ecPrime2028757 : Nat.Prime 2028757 := by
  refine fastPratt 2028757 2 21 [2, 2, 3, 169063] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime169063

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime5179 : Nat.Prime 5179 := by norm_num

private theorem ecPrime19543 : Nat.Prime 19543 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime119923 : Nat.Prime 119923 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime641 : Nat.Prime 641 := by norm_num

private theorem ecPrime1503787 : Nat.Prime 1503787 := by
  refine fastPratt 1503787 5 21 [2, 3, 17, 23, 641] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime23 | exact ecPrime641

private theorem ecPrime9588966612777973 : Nat.Prime 9588966612777973 := by
  refine fastPratt 9588966612777973 6 54 [2, 2, 3, 3, 7, 211, 119923, 1503787] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime211 | exact ecPrime119923 | exact ecPrime1503787

private theorem ecPrime38821198672220787940387241 : Nat.Prime 38821198672220787940387241 := by
  refine fastPratt 38821198672220787940387241 3 86 [2, 2, 2, 5, 5179, 19543, 9588966612777973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime5179 | exact ecPrime19543 | exact ecPrime9588966612777973

private theorem ecPrime9816246998360132437275053669512151244303697340796802601378780777 : Nat.Prime 9816246998360132437275053669512151244303697340796802601378780777 := by
  refine partialOrder 9816246998360132437275053669512151244303697340796802601378780777 2382229290952258841633053083187662611830810529323270303494997434 596676506330093773906869275210374712 119 [2, 2, 2, 947, 2028757, 38821198672220787940387241] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime947 | exact ecPrime2028757 | exact ecPrime38821198672220787940387241

public theorem primeLeaf : Nat.Prime 9816246998360132437275053669512151244303697340796802601378780777 := ecPrime9816246998360132437275053669512151244303697340796802601378780777

end TailCertificate.DNew.P3085F3

public theorem TailCertificate.DNew.prime_9816246998360132437275053669512151244303697340796802601378780777 : Nat.Prime 9816246998360132437275053669512151244303697340796802601378780777 := TailCertificate.DNew.P3085F3.primeLeaf

#print axioms TailCertificate.DNew.prime_9816246998360132437275053669512151244303697340796802601378780777

