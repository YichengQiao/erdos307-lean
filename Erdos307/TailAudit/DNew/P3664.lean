module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3664F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1289 : Nat.Prime 1289 := by norm_num

private theorem ecPrime6521 : Nat.Prime 6521 := by norm_num

private theorem ecPrime1260835351 : Nat.Prime 1260835351 := by
  refine fastPratt 1260835351 3 31 [2, 3, 5, 5, 1289, 6521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1289 | exact ecPrime6521

public theorem primeLeaf : Nat.Prime 1260835351 := ecPrime1260835351

end TailCertificate.DNew.P3664F0

public theorem TailCertificate.DNew.prime_1260835351 : Nat.Prime 1260835351 := TailCertificate.DNew.P3664F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1260835351


namespace TailCertificate.DNew.P3664F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime1237 : Nat.Prime 1237 := by norm_num

private theorem ecPrime13911289631 : Nat.Prime 13911289631 := by
  refine fastPratt 13911289631 7 34 [2, 5, 7, 7, 59, 389, 1237] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime59 | exact ecPrime389 | exact ecPrime1237

private theorem ecPrime83818103087071164702436921392703570776601 : Nat.Prime 83818103087071164702436921392703570776601 := by
  refine blsCheck 83818103087071164702436921392703570776601 47012699528966022340899089971350594666375 130206641067278368200 122904833761206399163 4 122904833761206399162 67 [2, 2, 2, 3, 3, 3, 5, 5, 97, 107, 167, 13911289631] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime97 | exact ecPrime107 | exact ecPrime167 | exact ecPrime13911289631

public theorem primeLeaf : Nat.Prime 83818103087071164702436921392703570776601 := ecPrime83818103087071164702436921392703570776601

end TailCertificate.DNew.P3664F1

public theorem TailCertificate.DNew.prime_83818103087071164702436921392703570776601 : Nat.Prime 83818103087071164702436921392703570776601 := TailCertificate.DNew.P3664F1.primeLeaf

#print axioms TailCertificate.DNew.prime_83818103087071164702436921392703570776601


namespace TailCertificate.DNew.P3664F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime2137 : Nat.Prime 2137 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime445183 : Nat.Prime 445183 := by norm_num

private theorem ecPrime25198248167 : Nat.Prime 25198248167 := by
  refine fastPratt 25198248167 5 35 [2, 7, 13, 311, 445183] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime311 | exact ecPrime445183

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime997 : Nat.Prime 997 := by norm_num

private theorem ecPrime242093 : Nat.Prime 242093 := by norm_num

private theorem ecPrime20335813 : Nat.Prime 20335813 := by
  refine fastPratt 20335813 2 25 [2, 2, 3, 7, 242093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime242093

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime7933 : Nat.Prime 7933 := by norm_num

private theorem ecPrime16652207899 : Nat.Prime 16652207899 := by
  refine fastPratt 16652207899 2 34 [2, 3, 3, 277, 421, 7933] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime277 | exact ecPrime421 | exact ecPrime7933

private theorem ecPrime57471331337606617136147626686843723391 : Nat.Prime 57471331337606617136147626686843723391 := by
  refine partialOrder 57471331337606617136147626686843723391 49444156152804099408926984533867976941 10128608319407199790170 74 [2, 3, 5, 997, 20335813, 16652207899] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime997 | exact ecPrime20335813 | exact ecPrime16652207899

private theorem ecPrime4261871403025273001097920210859886089395330117 : Nat.Prime 4261871403025273001097920210859886089395330117 := by
  refine fastPratt 4261871403025273001097920210859886089395330117 2 152 [2, 2, 113, 359, 457, 57471331337606617136147626686843723391] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime113 | exact ecPrime359 | exact ecPrime457 | exact ecPrime57471331337606617136147626686843723391

private theorem ecPrime5909523249298143979678879011374788341519956826486471784933707251 : Nat.Prime 5909523249298143979678879011374788341519956826486471784933707251 := by
  refine fastPratt 5909523249298143979678879011374788341519956826486471784933707251 2 212 [2, 5, 5, 5, 103, 2137, 25198248167, 4261871403025273001097920210859886089395330117] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime103 | exact ecPrime2137 | exact ecPrime25198248167 | exact ecPrime4261871403025273001097920210859886089395330117

public theorem primeLeaf : Nat.Prime 5909523249298143979678879011374788341519956826486471784933707251 := ecPrime5909523249298143979678879011374788341519956826486471784933707251

end TailCertificate.DNew.P3664F2

public theorem TailCertificate.DNew.prime_5909523249298143979678879011374788341519956826486471784933707251 : Nat.Prime 5909523249298143979678879011374788341519956826486471784933707251 := TailCertificate.DNew.P3664F2.primeLeaf

#print axioms TailCertificate.DNew.prime_5909523249298143979678879011374788341519956826486471784933707251

