module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2573F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime42491 : Nat.Prime 42491 := by norm_num

private theorem ecPrime114941 : Nat.Prime 114941 := by norm_num

private theorem ecPrime253965817613 : Nat.Prime 253965817613 := by
  refine fastPratt 253965817613 2 38 [2, 2, 13, 42491, 114941] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime42491 | exact ecPrime114941

public theorem primeLeaf : Nat.Prime 253965817613 := ecPrime253965817613

end TailCertificate.DNew.P2573F0

public theorem TailCertificate.DNew.prime_253965817613 : Nat.Prime 253965817613 := TailCertificate.DNew.P2573F0.primeLeaf

#print axioms TailCertificate.DNew.prime_253965817613


namespace TailCertificate.DNew.P2573F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime27091 : Nat.Prime 27091 := by norm_num

private theorem ecPrime3521831 : Nat.Prime 3521831 := by
  refine fastPratt 3521831 22 22 [2, 5, 13, 27091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime27091

private theorem ecPrime9859655983532280240149 : Nat.Prime 9859655983532280240149 := by
  refine blsCheck 9859655983532280240149 1284238917336483323423 2296233812 2176998701 1869 2176998700 32 [2, 2, 163, 3521831] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime163 | exact ecPrime3521831

public theorem primeLeaf : Nat.Prime 9859655983532280240149 := ecPrime9859655983532280240149

end TailCertificate.DNew.P2573F1

public theorem TailCertificate.DNew.prime_9859655983532280240149 : Nat.Prime 9859655983532280240149 := TailCertificate.DNew.P2573F1.primeLeaf

#print axioms TailCertificate.DNew.prime_9859655983532280240149


namespace TailCertificate.DNew.P2573F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime563 : Nat.Prime 563 := by norm_num

private theorem ecPrime19157 : Nat.Prime 19157 := by norm_num

private theorem ecPrime11432514461 : Nat.Prime 11432514461 := by
  refine fastPratt 11432514461 2 34 [2, 2, 5, 53, 563, 19157] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime53 | exact ecPrime563 | exact ecPrime19157

private theorem ecPrime18591561834836178823397539489 : Nat.Prime 18591561834836178823397539489 := by
  refine blsCheck 18591561834836178823397539489 4708322939216199404913878543 29633077482912 5097578260297 21 5097578260296 45 [2, 2, 2, 2, 2, 3, 3, 3, 3, 11432514461] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11432514461

public theorem primeLeaf : Nat.Prime 18591561834836178823397539489 := ecPrime18591561834836178823397539489

end TailCertificate.DNew.P2573F2

public theorem TailCertificate.DNew.prime_18591561834836178823397539489 : Nat.Prime 18591561834836178823397539489 := TailCertificate.DNew.P2573F2.primeLeaf

#print axioms TailCertificate.DNew.prime_18591561834836178823397539489


namespace TailCertificate.DNew.P2573F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime1129 : Nat.Prime 1129 := by norm_num

private theorem ecPrime1151 : Nat.Prime 1151 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime359621 : Nat.Prime 359621 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime864203 : Nat.Prime 864203 := by norm_num

private theorem ecPrime70194247068298287408446291613589 : Nat.Prime 70194247068298287408446291613589 := by
  refine blsCheck 70194247068298287408446291613589 39385440048174220944782998355056 175747778892 39813871751 2272593864 39813871750 38 [2, 2, 3, 3, 3, 7, 269, 864203] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime269 | exact ecPrime864203

private theorem ecPrime3635038846792583771920252392437350526737 : Nat.Prime 3635038846792583771920252392437350526737 := by
  refine fastPratt 3635038846792583771920252392437350526737 5 132 [2, 2, 2, 2, 3, 3, 359621, 70194247068298287408446291613589] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime359621 | exact ecPrime70194247068298287408446291613589

private theorem ecPrime774679689876953514645589856022223715321921883773 : Nat.Prime 774679689876953514645589856022223715321921883773 := by
  refine fastPratt 774679689876953514645589856022223715321921883773 2 160 [2, 2, 41, 1129, 1151, 3635038846792583771920252392437350526737] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime1129 | exact ecPrime1151 | exact ecPrime3635038846792583771920252392437350526737

public theorem primeLeaf : Nat.Prime 774679689876953514645589856022223715321921883773 := ecPrime774679689876953514645589856022223715321921883773

end TailCertificate.DNew.P2573F3

public theorem TailCertificate.DNew.prime_774679689876953514645589856022223715321921883773 : Nat.Prime 774679689876953514645589856022223715321921883773 := TailCertificate.DNew.P2573F3.primeLeaf

#print axioms TailCertificate.DNew.prime_774679689876953514645589856022223715321921883773

