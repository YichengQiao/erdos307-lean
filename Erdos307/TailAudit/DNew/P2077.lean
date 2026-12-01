module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2077F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime6329 : Nat.Prime 6329 := by norm_num

private theorem ecPrime28859 : Nat.Prime 28859 := by norm_num

private theorem ecPrime25936102763 : Nat.Prime 25936102763 := by
  refine fastPratt 25936102763 2 35 [2, 71, 6329, 28859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime71 | exact ecPrime6329 | exact ecPrime28859

public theorem primeLeaf : Nat.Prime 25936102763 := ecPrime25936102763

end TailCertificate.DNew.P2077F0

public theorem TailCertificate.DNew.prime_25936102763 : Nat.Prime 25936102763 := TailCertificate.DNew.P2077F0.primeLeaf

#print axioms TailCertificate.DNew.prime_25936102763


namespace TailCertificate.DNew.P2077F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime241651 : Nat.Prime 241651 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime19081 : Nat.Prime 19081 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime4463 : Nat.Prime 4463 := by norm_num

private theorem ecPrime10973 : Nat.Prime 10973 := by norm_num

private theorem ecPrime23959795135751 : Nat.Prime 23959795135751 := by
  refine fastPratt 23959795135751 19 45 [2, 5, 5, 5, 19, 103, 4463, 10973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime103 | exact ecPrime4463 | exact ecPrime10973

private theorem ecPrime434318008436001589451 : Nat.Prime 434318008436001589451 := by
  refine fastPratt 434318008436001589451 2 69 [2, 5, 5, 19, 19081, 23959795135751] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime19081 | exact ecPrime23959795135751

private theorem ecPrime108768864760678494055750637 : Nat.Prime 108768864760678494055750637 := by
  refine fastPratt 108768864760678494055750637 2 87 [2, 2, 137, 457, 434318008436001589451] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime137 | exact ecPrime457 | exact ecPrime434318008436001589451

private theorem ecPrime157704629629696312602397183090123 : Nat.Prime 157704629629696312602397183090123 := by
  refine fastPratt 157704629629696312602397183090123 5 107 [2, 3, 241651, 108768864760678494055750637] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime241651 | exact ecPrime108768864760678494055750637

public theorem primeLeaf : Nat.Prime 157704629629696312602397183090123 := ecPrime157704629629696312602397183090123

end TailCertificate.DNew.P2077F1

public theorem TailCertificate.DNew.prime_157704629629696312602397183090123 : Nat.Prime 157704629629696312602397183090123 := TailCertificate.DNew.P2077F1.primeLeaf

#print axioms TailCertificate.DNew.prime_157704629629696312602397183090123


namespace TailCertificate.DNew.P2077F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime23509 : Nat.Prime 23509 := by norm_num

private theorem ecPrime25111 : Nat.Prime 25111 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime1451 : Nat.Prime 1451 := by norm_num

private theorem ecPrime152423 : Nat.Prime 152423 := by norm_num

private theorem ecPrime4171299682923241597 : Nat.Prime 4171299682923241597 := by
  refine fastPratt 4171299682923241597 2 62 [2, 2, 3, 3, 3, 7, 13, 71, 151, 179, 1451, 152423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime71 | exact ecPrime151 | exact ecPrime179 | exact ecPrime1451 | exact ecPrime152423

private theorem ecPrime93352737626913936866705498244214410550543735248532614740976573987677 : Nat.Prime 93352737626913936866705498244214410550543735248532614740976573987677 := by
  refine blsCheck 93352737626913936866705498244214410550543735248532614740976573987677 26479776447018431215721534402734715969530016106964405327188039787077 32671947255542848870282829653004 15182346980519550787257015873857 87453 15182346980519550787257015873856 105 [2, 2, 31, 107, 23509, 25111, 4171299682923241597] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime107 | exact ecPrime23509 | exact ecPrime25111 | exact ecPrime4171299682923241597

private theorem ecPrime142456277618670667658592590320671190500129739989260770094730251905195103 : Nat.Prime 142456277618670667658592590320671190500129739989260770094730251905195103 := by
  refine fastPratt 142456277618670667658592590320671190500129739989260770094730251905195103 5 237 [2, 7, 109, 93352737626913936866705498244214410550543735248532614740976573987677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime109 | exact ecPrime93352737626913936866705498244214410550543735248532614740976573987677

public theorem primeLeaf : Nat.Prime 142456277618670667658592590320671190500129739989260770094730251905195103 := ecPrime142456277618670667658592590320671190500129739989260770094730251905195103

end TailCertificate.DNew.P2077F2

public theorem TailCertificate.DNew.prime_142456277618670667658592590320671190500129739989260770094730251905195103 : Nat.Prime 142456277618670667658592590320671190500129739989260770094730251905195103 := TailCertificate.DNew.P2077F2.primeLeaf

#print axioms TailCertificate.DNew.prime_142456277618670667658592590320671190500129739989260770094730251905195103

