module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0545F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime42391 : Nat.Prime 42391 := by norm_num

public theorem primeLeaf : Nat.Prime 42391 := ecPrime42391

end TailCertificate.DNew.P0545F0

public theorem TailCertificate.DNew.prime_42391 : Nat.Prime 42391 := TailCertificate.DNew.P0545F0.primeLeaf

#print axioms TailCertificate.DNew.prime_42391


namespace TailCertificate.DNew.P0545F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime1181 : Nat.Prime 1181 := by norm_num

private theorem ecPrime10247 : Nat.Prime 10247 := by norm_num

private theorem ecPrime19217510717 : Nat.Prime 19217510717 := by
  refine fastPratt 19217510717 2 35 [2, 2, 397, 1181, 10247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime397 | exact ecPrime1181 | exact ecPrime10247

public theorem primeLeaf : Nat.Prime 19217510717 := ecPrime19217510717

end TailCertificate.DNew.P0545F1

public theorem TailCertificate.DNew.prime_19217510717 : Nat.Prime 19217510717 := TailCertificate.DNew.P0545F1.primeLeaf

#print axioms TailCertificate.DNew.prime_19217510717


namespace TailCertificate.DNew.P0545F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime162691 : Nat.Prime 162691 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime9929 : Nat.Prime 9929 := by norm_num

private theorem ecPrime1429777 : Nat.Prime 1429777 := by
  refine fastPratt 1429777 5 21 [2, 2, 2, 2, 3, 3, 9929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime9929

private theorem ecPrime6513131797397 : Nat.Prime 6513131797397 := by
  refine fastPratt 6513131797397 3 43 [2, 2, 7, 162691, 1429777] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime162691 | exact ecPrime1429777

private theorem ecPrime107401543339076531 : Nat.Prime 107401543339076531 := by
  refine fastPratt 107401543339076531 2 57 [2, 5, 17, 97, 6513131797397] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime97 | exact ecPrime6513131797397

private theorem ecPrime74321867990640959453 : Nat.Prime 74321867990640959453 := by
  refine fastPratt 74321867990640959453 2 67 [2, 2, 173, 107401543339076531] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime173 | exact ecPrime107401543339076531

public theorem primeLeaf : Nat.Prime 74321867990640959453 := ecPrime74321867990640959453

end TailCertificate.DNew.P0545F2

public theorem TailCertificate.DNew.prime_74321867990640959453 : Nat.Prime 74321867990640959453 := TailCertificate.DNew.P0545F2.primeLeaf

#print axioms TailCertificate.DNew.prime_74321867990640959453


namespace TailCertificate.DNew.P0545F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime2063 : Nat.Prime 2063 := by norm_num

private theorem ecPrime32467 : Nat.Prime 32467 := by norm_num

private theorem ecPrime18620279039 : Nat.Prime 18620279039 := by
  refine fastPratt 18620279039 13 35 [2, 139, 2063, 32467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime139 | exact ecPrime2063 | exact ecPrime32467

private theorem ecPrime37240558079 : Nat.Prime 37240558079 := by
  refine fastPratt 37240558079 7 36 [2, 18620279039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime18620279039

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime337 : Nat.Prime 337 := by norm_num

private theorem ecPrime131431 : Nat.Prime 131431 := by norm_num

private theorem ecPrime797260447 : Nat.Prime 797260447 := by
  refine fastPratt 797260447 7 30 [2, 3, 3, 337, 131431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime337 | exact ecPrime131431

private theorem ecPrime46241105927 : Nat.Prime 46241105927 := by
  refine fastPratt 46241105927 5 36 [2, 29, 797260447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime797260447

private theorem ecPrime650089891340217796239169395483869231 : Nat.Prime 650089891340217796239169395483869231 := by
  refine partialOrder 650089891340217796239169395483869231 691660012325279453633567658087057 17220445909116346342330 74 [2, 5, 37240558079, 46241105927] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37240558079 | exact ecPrime46241105927

public theorem primeLeaf : Nat.Prime 650089891340217796239169395483869231 := ecPrime650089891340217796239169395483869231

end TailCertificate.DNew.P0545F3

public theorem TailCertificate.DNew.prime_650089891340217796239169395483869231 : Nat.Prime 650089891340217796239169395483869231 := TailCertificate.DNew.P0545F3.primeLeaf

#print axioms TailCertificate.DNew.prime_650089891340217796239169395483869231


namespace TailCertificate.DNew.P0545F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime1583 : Nat.Prime 1583 := by norm_num

private theorem ecPrime14737 : Nat.Prime 14737 := by norm_num

private theorem ecPrime46657343 : Nat.Prime 46657343 := by
  refine fastPratt 46657343 5 26 [2, 1583, 14737] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1583 | exact ecPrime14737

private theorem ecPrime18250201441877331741326972710050674841260177 : Nat.Prime 18250201441877331741326972710050674841260177 := by
  refine blsCheck 18250201441877331741326972710050674841260177 1071639719336405625693841318346688024526588 507275802998224 343412150264717 70921737774293 343412150264716 49 [2, 2, 2, 2, 13, 167, 313, 46657343] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime167 | exact ecPrime313 | exact ecPrime46657343

public theorem primeLeaf : Nat.Prime 18250201441877331741326972710050674841260177 := ecPrime18250201441877331741326972710050674841260177

end TailCertificate.DNew.P0545F4

public theorem TailCertificate.DNew.prime_18250201441877331741326972710050674841260177 : Nat.Prime 18250201441877331741326972710050674841260177 := TailCertificate.DNew.P0545F4.primeLeaf

#print axioms TailCertificate.DNew.prime_18250201441877331741326972710050674841260177

