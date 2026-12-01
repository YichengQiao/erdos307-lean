module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0560F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1279 : Nat.Prime 1279 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime45589 : Nat.Prime 45589 := by norm_num

private theorem ecPrime10941361 : Nat.Prime 10941361 := by
  refine fastPratt 10941361 19 24 [2, 2, 2, 2, 3, 5, 45589] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime45589

private theorem ecPrime196944499 : Nat.Prime 196944499 := by
  refine fastPratt 196944499 2 28 [2, 3, 3, 10941361] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime10941361

private theorem ecPrime7052976398189 : Nat.Prime 7052976398189 := by
  refine fastPratt 7052976398189 2 43 [2, 2, 7, 1279, 196944499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1279 | exact ecPrime196944499

public theorem primeLeaf : Nat.Prime 7052976398189 := ecPrime7052976398189

end TailCertificate.DNew.P0560F0

public theorem TailCertificate.DNew.prime_7052976398189 : Nat.Prime 7052976398189 := TailCertificate.DNew.P0560F0.primeLeaf

#print axioms TailCertificate.DNew.prime_7052976398189


namespace TailCertificate.DNew.P0560F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime16223 : Nat.Prime 16223 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime691 : Nat.Prime 691 := by norm_num

private theorem ecPrime2081 : Nat.Prime 2081 := by norm_num

private theorem ecPrime4093 : Nat.Prime 4093 := by norm_num

private theorem ecPrime31641067868929 : Nat.Prime 31641067868929 := by
  refine fastPratt 31641067868929 17 45 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 691, 2081, 4093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime691 | exact ecPrime2081 | exact ecPrime4093

private theorem ecPrime22591722458415307 : Nat.Prime 22591722458415307 := by
  refine fastPratt 22591722458415307 5 55 [2, 3, 7, 17, 31641067868929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime31641067868929

private theorem ecPrime4686872505907441067595269 : Nat.Prime 4686872505907441067595269 := by
  refine fastPratt 4686872505907441067595269 2 82 [2, 2, 23, 139, 16223, 22591722458415307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime139 | exact ecPrime16223 | exact ecPrime22591722458415307

public theorem primeLeaf : Nat.Prime 4686872505907441067595269 := ecPrime4686872505907441067595269

end TailCertificate.DNew.P0560F1

public theorem TailCertificate.DNew.prime_4686872505907441067595269 : Nat.Prime 4686872505907441067595269 := TailCertificate.DNew.P0560F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4686872505907441067595269


namespace TailCertificate.DNew.P0560F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime888961 : Nat.Prime 888961 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime523 : Nat.Prime 523 := by norm_num

private theorem ecPrime834131 : Nat.Prime 834131 := by norm_num

private theorem ecPrime759948393647 : Nat.Prime 759948393647 := by
  refine fastPratt 759948393647 7 40 [2, 13, 67, 523, 834131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime67 | exact ecPrime523 | exact ecPrime834131

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime547 : Nat.Prime 547 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime607 : Nat.Prime 607 := by norm_num

private theorem ecPrime4013 : Nat.Prime 4013 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime43627 : Nat.Prime 43627 := by norm_num

private theorem ecPrime383 : Nat.Prime 383 := by norm_num

private theorem ecPrime7621 : Nat.Prime 7621 := by norm_num

private theorem ecPrime5837687 : Nat.Prime 5837687 := by
  refine fastPratt 5837687 5 23 [2, 383, 7621] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime383 | exact ecPrime7621

private theorem ecPrime6733833741995877705022816079563 : Nat.Prime 6733833741995877705022816079563 := by
  refine partialOrder 6733833741995877705022816079563 1494416595387042742698054589636 11352140675365926 54 [2, 3, 17, 19, 23, 43627, 5837687] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime19 | exact ecPrime23 | exact ecPrime43627 | exact ecPrime5837687

private theorem ecPrime228950347227859841970775746705143 : Nat.Prime 228950347227859841970775746705143 := by
  refine fastPratt 228950347227859841970775746705143 5 108 [2, 17, 6733833741995877705022816079563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime6733833741995877705022816079563

private theorem ecPrime1806921735308619380275853641055614435068573133 : Nat.Prime 1806921735308619380275853641055614435068573133 := by
  refine fastPratt 1806921735308619380275853641055614435068573133 2 151 [2, 2, 3, 3, 7, 13, 23, 43, 607, 4013, 228950347227859841970775746705143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime23 | exact ecPrime43 | exact ecPrime607 | exact ecPrime4013 | exact ecPrime228950347227859841970775746705143

private theorem ecPrime32456625681403250435595669580146393949873647084175339 : Nat.Prime 32456625681403250435595669580146393949873647084175339 := by
  refine fastPratt 32456625681403250435595669580146393949873647084175339 2 175 [2, 3, 13, 421, 547, 1806921735308619380275853641055614435068573133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime421 | exact ecPrime547 | exact ecPrime1806921735308619380275853641055614435068573133

private theorem ecPrime22322975487617779885932878467023308252493142477194845907023863617303591635041 : Nat.Prime 22322975487617779885932878467023308252493142477194845907023863617303591635041 := by
  refine fastPratt 22322975487617779885932878467023308252493142477194845907023863617303591635041 13 254 [2, 2, 2, 2, 2, 3, 3, 5, 7, 101, 888961, 759948393647, 32456625681403250435595669580146393949873647084175339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime101 | exact ecPrime888961 | exact ecPrime759948393647 | exact ecPrime32456625681403250435595669580146393949873647084175339

public theorem primeLeaf : Nat.Prime 22322975487617779885932878467023308252493142477194845907023863617303591635041 := ecPrime22322975487617779885932878467023308252493142477194845907023863617303591635041

end TailCertificate.DNew.P0560F2

public theorem TailCertificate.DNew.prime_22322975487617779885932878467023308252493142477194845907023863617303591635041 : Nat.Prime 22322975487617779885932878467023308252493142477194845907023863617303591635041 := TailCertificate.DNew.P0560F2.primeLeaf

#print axioms TailCertificate.DNew.prime_22322975487617779885932878467023308252493142477194845907023863617303591635041

