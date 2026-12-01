module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0573F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime1049 : Nat.Prime 1049 := by norm_num

private theorem ecPrime10891 : Nat.Prime 10891 := by norm_num

private theorem ecPrime119953 : Nat.Prime 119953 := by norm_num

private theorem ecPrime5225632493 : Nat.Prime 5225632493 := by
  refine fastPratt 5225632493 2 33 [2, 2, 10891, 119953] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime10891 | exact ecPrime119953

private theorem ecPrime167220239777 : Nat.Prime 167220239777 := by
  refine fastPratt 167220239777 3 38 [2, 2, 2, 2, 2, 5225632493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5225632493

private theorem ecPrime46186865328878073047 : Nat.Prime 46186865328878073047 := by
  refine fastPratt 46186865328878073047 5 66 [2, 13, 13, 19, 41, 1049, 167220239777] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime19 | exact ecPrime41 | exact ecPrime1049 | exact ecPrime167220239777

public theorem primeLeaf : Nat.Prime 46186865328878073047 := ecPrime46186865328878073047

end TailCertificate.DNew.P0573F0

public theorem TailCertificate.DNew.prime_46186865328878073047 : Nat.Prime 46186865328878073047 := TailCertificate.DNew.P0573F0.primeLeaf

#print axioms TailCertificate.DNew.prime_46186865328878073047


namespace TailCertificate.DNew.P0573F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime1193 : Nat.Prime 1193 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime383 : Nat.Prime 383 := by norm_num

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime2257403 : Nat.Prime 2257403 := by
  refine fastPratt 2257403 2 22 [2, 7, 383, 421] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime383 | exact ecPrime421

private theorem ecPrime81266509 : Nat.Prime 81266509 := by
  refine fastPratt 81266509 2 27 [2, 2, 3, 3, 2257403] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2257403

private theorem ecPrime17113834056050103094124603 : Nat.Prime 17113834056050103094124603 := by
  refine partialOrder 17113834056050103094124603 3055648158341756067076858 19584090937874 45 [2, 101, 1193, 81266509] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime1193 | exact ecPrime81266509

public theorem primeLeaf : Nat.Prime 17113834056050103094124603 := ecPrime17113834056050103094124603

end TailCertificate.DNew.P0573F1

public theorem TailCertificate.DNew.prime_17113834056050103094124603 : Nat.Prime 17113834056050103094124603 := TailCertificate.DNew.P0573F1.primeLeaf

#print axioms TailCertificate.DNew.prime_17113834056050103094124603


namespace TailCertificate.DNew.P0573F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime69233 : Nat.Prime 69233 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime12377 : Nat.Prime 12377 := by norm_num

private theorem ecPrime138498631 : Nat.Prime 138498631 := by
  refine fastPratt 138498631 3 28 [2, 3, 5, 373, 12377] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime373 | exact ecPrime12377

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime599 : Nat.Prime 599 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime662917 : Nat.Prime 662917 := by norm_num

private theorem ecPrime481277743 : Nat.Prime 481277743 := by
  refine fastPratt 481277743 3 29 [2, 3, 11, 11, 662917] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime662917

private theorem ecPrime230051723709487 : Nat.Prime 230051723709487 := by
  refine fastPratt 230051723709487 3 48 [2, 3, 7, 19, 599, 481277743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime599 | exact ecPrime481277743

private theorem ecPrime13935136874370292897803586412288456035873717419403370525107903 : Nat.Prime 13935136874370292897803586412288456035873717419403370525107903 := by
  refine partialOrder 13935136874370292897803586412288456035873717419403370525107903 10701615897713112273524030347786575527068733220641701112020798 191343429865595474097271516271142 108 [2, 3, 3, 61, 79, 69233, 138498631, 230051723709487] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime79 | exact ecPrime69233 | exact ecPrime138498631 | exact ecPrime230051723709487

public theorem primeLeaf : Nat.Prime 13935136874370292897803586412288456035873717419403370525107903 := ecPrime13935136874370292897803586412288456035873717419403370525107903

end TailCertificate.DNew.P0573F2

public theorem TailCertificate.DNew.prime_13935136874370292897803586412288456035873717419403370525107903 : Nat.Prime 13935136874370292897803586412288456035873717419403370525107903 := TailCertificate.DNew.P0573F2.primeLeaf

#print axioms TailCertificate.DNew.prime_13935136874370292897803586412288456035873717419403370525107903

