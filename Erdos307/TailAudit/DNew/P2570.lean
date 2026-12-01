module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2570F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime683299 : Nat.Prime 683299 := by norm_num

private theorem ecPrime2733197 : Nat.Prime 2733197 := by
  refine fastPratt 2733197 2 22 [2, 2, 683299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime683299

public theorem primeLeaf : Nat.Prime 2733197 := ecPrime2733197

end TailCertificate.DNew.P2570F0

public theorem TailCertificate.DNew.prime_2733197 : Nat.Prime 2733197 := TailCertificate.DNew.P2570F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2733197


namespace TailCertificate.DNew.P2570F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime5501 : Nat.Prime 5501 := by norm_num

private theorem ecPrime14918713 : Nat.Prime 14918713 := by
  refine fastPratt 14918713 7 24 [2, 2, 2, 3, 113, 5501] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime113 | exact ecPrime5501

private theorem ecPrime5997322627 : Nat.Prime 5997322627 := by
  refine fastPratt 5997322627 2 33 [2, 3, 67, 14918713] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime67 | exact ecPrime14918713

public theorem primeLeaf : Nat.Prime 5997322627 := ecPrime5997322627

end TailCertificate.DNew.P2570F1

public theorem TailCertificate.DNew.prime_5997322627 : Nat.Prime 5997322627 := TailCertificate.DNew.P2570F1.primeLeaf

#print axioms TailCertificate.DNew.prime_5997322627


namespace TailCertificate.DNew.P2570F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime383 : Nat.Prime 383 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime118043 : Nat.Prime 118043 := by norm_num

private theorem ecPrime3069119 : Nat.Prime 3069119 := by
  refine fastPratt 3069119 7 22 [2, 13, 118043] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime118043

private theorem ecPrime21158506387 : Nat.Prime 21158506387 := by
  refine fastPratt 21158506387 5 35 [2, 3, 3, 383, 3069119] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime383 | exact ecPrime3069119

private theorem ecPrime1019580029263003908898301058275689 : Nat.Prime 1019580029263003908898301058275689 := by
  refine blsCheck 1019580029263003908898301058275689 748449697935144546395820915658869 4570237379592 1767255933253 48813933 1767255933252 43 [2, 2, 2, 3, 3, 3, 21158506387] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime21158506387

public theorem primeLeaf : Nat.Prime 1019580029263003908898301058275689 := ecPrime1019580029263003908898301058275689

end TailCertificate.DNew.P2570F2

public theorem TailCertificate.DNew.prime_1019580029263003908898301058275689 : Nat.Prime 1019580029263003908898301058275689 := TailCertificate.DNew.P2570F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1019580029263003908898301058275689


namespace TailCertificate.DNew.P2570F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime8731 : Nat.Prime 8731 := by norm_num

private theorem ecPrime218527 : Nat.Prime 218527 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime248869 : Nat.Prime 248869 := by norm_num

private theorem ecPrime289683517 : Nat.Prime 289683517 := by
  refine fastPratt 289683517 2 29 [2, 2, 3, 97, 248869] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime248869

private theorem ecPrime3401779516929884614329051594526864934065948377075972222881 : Nat.Prime 3401779516929884614329051594526864934065948377075972222881 := by
  refine blsCheck 3401779516929884614329051594526864934065948377075972222881 1516987573722264676967203261876891102974892622957574045739 88432694730687444640 80595104642718847017 434991172455946540 80595104642718847016 67 [2, 2, 2, 2, 2, 5, 8731, 218527, 289683517] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime8731 | exact ecPrime218527 | exact ecPrime289683517

public theorem primeLeaf : Nat.Prime 3401779516929884614329051594526864934065948377075972222881 := ecPrime3401779516929884614329051594526864934065948377075972222881

end TailCertificate.DNew.P2570F3

public theorem TailCertificate.DNew.prime_3401779516929884614329051594526864934065948377075972222881 : Nat.Prime 3401779516929884614329051594526864934065948377075972222881 := TailCertificate.DNew.P2570F3.primeLeaf

#print axioms TailCertificate.DNew.prime_3401779516929884614329051594526864934065948377075972222881

