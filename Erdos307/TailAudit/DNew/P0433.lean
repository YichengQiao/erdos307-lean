module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0433F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime454673 : Nat.Prime 454673 := by norm_num

private theorem ecPrime748299425945995314953 : Nat.Prime 748299425945995314953 := by
  refine blsCheck 748299425945995314953 391603197101274288098 40011224 31433747 467424 31433746 26 [2, 2, 2, 11, 454673] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime454673

public theorem primeLeaf : Nat.Prime 748299425945995314953 := ecPrime748299425945995314953

end TailCertificate.DNew.P0433F0

public theorem TailCertificate.DNew.prime_748299425945995314953 : Nat.Prime 748299425945995314953 := TailCertificate.DNew.P0433F0.primeLeaf

#print axioms TailCertificate.DNew.prime_748299425945995314953


namespace TailCertificate.DNew.P0433F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1847 : Nat.Prime 1847 := by norm_num

private theorem ecPrime41813 : Nat.Prime 41813 := by norm_num

private theorem ecPrime613439431845322846505112743 : Nat.Prime 613439431845322846505112743 := by
  refine blsCheck 613439431845322846505112743 580828936877746376532802331 1081200554 921350435 524758122 921350433 31 [2, 7, 1847, 41813] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1847 | exact ecPrime41813

public theorem primeLeaf : Nat.Prime 613439431845322846505112743 := ecPrime613439431845322846505112743

end TailCertificate.DNew.P0433F1

public theorem TailCertificate.DNew.prime_613439431845322846505112743 : Nat.Prime 613439431845322846505112743 := TailCertificate.DNew.P0433F1.primeLeaf

#print axioms TailCertificate.DNew.prime_613439431845322846505112743


namespace TailCertificate.DNew.P0433F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime449 : Nat.Prime 449 := by norm_num

private theorem ecPrime1277 : Nat.Prime 1277 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime54673 : Nat.Prime 54673 := by norm_num

private theorem ecPrime1202807 : Nat.Prime 1202807 := by
  refine fastPratt 1202807 7 21 [2, 11, 54673] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime54673

private theorem ecPrime1768126291 : Nat.Prime 1768126291 := by
  refine fastPratt 1768126291 2 31 [2, 3, 5, 7, 7, 1202807] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime1202807

private theorem ecPrime2347 : Nat.Prime 2347 := by norm_num

private theorem ecPrime31469 : Nat.Prime 31469 := by norm_num

private theorem ecPrime40127 : Nat.Prime 40127 := by norm_num

private theorem ecPrime10593529 : Nat.Prime 10593529 := by
  refine fastPratt 10593529 13 24 [2, 2, 2, 3, 11, 40127] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime40127

private theorem ecPrime635611741 : Nat.Prime 635611741 := by
  refine fastPratt 635611741 6 30 [2, 2, 3, 5, 10593529] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime10593529

private theorem ecPrime281669091687363379 : Nat.Prime 281669091687363379 := by
  refine fastPratt 281669091687363379 10 58 [2, 3, 2347, 31469, 635611741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2347 | exact ecPrime31469 | exact ecPrime635611741

private theorem ecPrime278996705775086048289727994786929331833177847029351037 : Nat.Prime 278996705775086048289727994786929331833177847029351037 := by
  refine partialOrder 278996705775086048289727994786929331833177847029351037 133801014163069158389913518027039868893719853482732816 586613492779910283037108624778164 109 [2, 2, 7, 23, 31, 59, 1768126291, 281669091687363379] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23 | exact ecPrime31 | exact ecPrime59 | exact ecPrime1768126291 | exact ecPrime281669091687363379

private theorem ecPrime73265883606613313046840003976174442555782584211620122199112859 : Nat.Prime 73265883606613313046840003976174442555782584211620122199112859 := by
  refine fastPratt 73265883606613313046840003976174442555782584211620122199112859 2 206 [2, 229, 449, 1277, 278996705775086048289727994786929331833177847029351037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime229 | exact ecPrime449 | exact ecPrime1277 | exact ecPrime278996705775086048289727994786929331833177847029351037

public theorem primeLeaf : Nat.Prime 73265883606613313046840003976174442555782584211620122199112859 := ecPrime73265883606613313046840003976174442555782584211620122199112859

end TailCertificate.DNew.P0433F2

public theorem TailCertificate.DNew.prime_73265883606613313046840003976174442555782584211620122199112859 : Nat.Prime 73265883606613313046840003976174442555782584211620122199112859 := TailCertificate.DNew.P0433F2.primeLeaf

#print axioms TailCertificate.DNew.prime_73265883606613313046840003976174442555782584211620122199112859

