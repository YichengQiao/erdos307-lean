module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2216F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime317963 : Nat.Prime 317963 := by norm_num

private theorem ecPrime303972629 : Nat.Prime 303972629 := by
  refine fastPratt 303972629 2 29 [2, 2, 239, 317963] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime239 | exact ecPrime317963

public theorem primeLeaf : Nat.Prime 303972629 := ecPrime303972629

end TailCertificate.DNew.P2216F0

public theorem TailCertificate.DNew.prime_303972629 : Nat.Prime 303972629 := TailCertificate.DNew.P2216F0.primeLeaf

#print axioms TailCertificate.DNew.prime_303972629


namespace TailCertificate.DNew.P2216F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime9161 : Nat.Prime 9161 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime1835131 : Nat.Prime 1835131 := by
  refine fastPratt 1835131 10 21 [2, 3, 5, 11, 67, 83] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime67 | exact ecPrime83

private theorem ecPrime87618493993305981897197 : Nat.Prime 87618493993305981897197 := by
  refine blsCheck 87618493993305981897197 77733558279183229057331 67246540364 25259996373 19 25259996372 36 [2, 2, 9161, 1835131] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime9161 | exact ecPrime1835131

private theorem ecPrime19626542654500539944972129 : Nat.Prime 19626542654500539944972129 := by
  refine fastPratt 19626542654500539944972129 3 85 [2, 2, 2, 2, 2, 7, 87618493993305981897197] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime87618493993305981897197

public theorem primeLeaf : Nat.Prime 19626542654500539944972129 := ecPrime19626542654500539944972129

end TailCertificate.DNew.P2216F1

public theorem TailCertificate.DNew.prime_19626542654500539944972129 : Nat.Prime 19626542654500539944972129 := TailCertificate.DNew.P2216F1.primeLeaf

#print axioms TailCertificate.DNew.prime_19626542654500539944972129


namespace TailCertificate.DNew.P2216F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime2963 : Nat.Prime 2963 := by norm_num

private theorem ecPrime874277 : Nat.Prime 874277 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime623393 : Nat.Prime 623393 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime668959 : Nat.Prime 668959 := by norm_num

private theorem ecPrime14717099 : Nat.Prime 14717099 := by
  refine fastPratt 14717099 2 24 [2, 11, 668959] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime668959

private theorem ecPrime7981846752309091 : Nat.Prime 7981846752309091 := by
  refine fastPratt 7981846752309091 7 53 [2, 3, 5, 29, 623393, 14717099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime623393 | exact ecPrime14717099

private theorem ecPrime110693603002049930050740705802880434940257266402847398842486175212383109620060759 : Nat.Prime 110693603002049930050740705802880434940257266402847398842486175212383109620060759 := by
  refine blsCheck 110693603002049930050740705802880434940257266402847398842486175212383109620060759 21675192175776655250228271495265538835603589545488433340192563145754561836872273 4838379701917804299501505794 1174383769744907350915792739 4728491673503130006331172 1174383769744907350915792738 92 [2, 3, 3, 13, 2963, 874277, 7981846752309091] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime2963 | exact ecPrime874277 | exact ecPrime7981846752309091

public theorem primeLeaf : Nat.Prime 110693603002049930050740705802880434940257266402847398842486175212383109620060759 := ecPrime110693603002049930050740705802880434940257266402847398842486175212383109620060759

end TailCertificate.DNew.P2216F2

public theorem TailCertificate.DNew.prime_110693603002049930050740705802880434940257266402847398842486175212383109620060759 : Nat.Prime 110693603002049930050740705802880434940257266402847398842486175212383109620060759 := TailCertificate.DNew.P2216F2.primeLeaf

#print axioms TailCertificate.DNew.prime_110693603002049930050740705802880434940257266402847398842486175212383109620060759

