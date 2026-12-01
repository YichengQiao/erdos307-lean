module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2163F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime2161 : Nat.Prime 2161 := by norm_num

private theorem ecPrime169373 : Nat.Prime 169373 := by norm_num

private theorem ecPrime543166338653 : Nat.Prime 543166338653 := by
  refine fastPratt 543166338653 2 39 [2, 2, 7, 53, 2161, 169373] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime53 | exact ecPrime2161 | exact ecPrime169373

private theorem ecPrime84733948829869 : Nat.Prime 84733948829869 := by
  refine fastPratt 84733948829869 6 47 [2, 2, 3, 13, 543166338653] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime543166338653

public theorem primeLeaf : Nat.Prime 84733948829869 := ecPrime84733948829869

end TailCertificate.DNew.P2163F0

public theorem TailCertificate.DNew.prime_84733948829869 : Nat.Prime 84733948829869 := TailCertificate.DNew.P2163F0.primeLeaf

#print axioms TailCertificate.DNew.prime_84733948829869


namespace TailCertificate.DNew.P2163F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime883237 : Nat.Prime 883237 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime539849 : Nat.Prime 539849 := by norm_num

private theorem ecPrime64781881 : Nat.Prime 64781881 := by
  refine fastPratt 64781881 7 26 [2, 2, 2, 3, 5, 539849] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime539849

private theorem ecPrime7896050083573987 : Nat.Prime 7896050083573987 := by
  refine fastPratt 7896050083573987 2 53 [2, 3, 23, 883237, 64781881] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime883237 | exact ecPrime64781881

public theorem primeLeaf : Nat.Prime 7896050083573987 := ecPrime7896050083573987

end TailCertificate.DNew.P2163F1

public theorem TailCertificate.DNew.prime_7896050083573987 : Nat.Prime 7896050083573987 := TailCertificate.DNew.P2163F1.primeLeaf

#print axioms TailCertificate.DNew.prime_7896050083573987


namespace TailCertificate.DNew.P2163F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime787 : Nat.Prime 787 := by norm_num

private theorem ecPrime22476721 : Nat.Prime 22476721 := by
  refine fastPratt 22476721 26 25 [2, 2, 2, 2, 3, 5, 7, 17, 787] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime17 | exact ecPrime787

private theorem ecPrime5556866439940249114327 : Nat.Prime 5556866439940249114327 := by
  refine blsCheck 5556866439940249114327 73692611328183019206 134860326 55124591 305535 55124590 28 [2, 3, 22476721] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime22476721

private theorem ecPrime7968546474874317229944919 : Nat.Prime 7968546474874317229944919 := by
  refine fastPratt 7968546474874317229944919 3 83 [2, 3, 239, 5556866439940249114327] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime239 | exact ecPrime5556866439940249114327

public theorem primeLeaf : Nat.Prime 7968546474874317229944919 := ecPrime7968546474874317229944919

end TailCertificate.DNew.P2163F2

public theorem TailCertificate.DNew.prime_7968546474874317229944919 : Nat.Prime 7968546474874317229944919 := TailCertificate.DNew.P2163F2.primeLeaf

#print axioms TailCertificate.DNew.prime_7968546474874317229944919


namespace TailCertificate.DNew.P2163F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime839 : Nat.Prime 839 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime586571 : Nat.Prime 586571 := by norm_num

private theorem ecPrime187702721 : Nat.Prime 187702721 := by
  refine fastPratt 187702721 3 28 [2, 2, 2, 2, 2, 2, 5, 586571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime586571

private theorem ecPrime7132703399 : Nat.Prime 7132703399 := by
  refine fastPratt 7132703399 17 33 [2, 19, 187702721] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime187702721

private theorem ecPrime1155497950639 : Nat.Prime 1155497950639 := by
  refine fastPratt 1155497950639 3 41 [2, 3, 3, 3, 3, 7132703399] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7132703399

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime2803 : Nat.Prime 2803 := by norm_num

private theorem ecPrime258413 : Nat.Prime 258413 := by norm_num

private theorem ecPrime14689445638921 : Nat.Prime 14689445638921 := by
  refine fastPratt 14689445638921 17 44 [2, 2, 2, 3, 5, 13, 13, 2803, 258413] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime2803 | exact ecPrime258413

private theorem ecPrime123693553652983828899324837315688839595776601244472001923061 : Nat.Prime 123693553652983828899324837315688839595776601244472001923061 := by
  refine partialOrder 123693553652983828899324837315688839595776601244472001923061 24256614796884839896956364635652361526283799795111856207405 854452248862621285662600926460 100 [2, 2, 3, 5, 839, 1155497950639, 14689445638921] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime839 | exact ecPrime1155497950639 | exact ecPrime14689445638921

public theorem primeLeaf : Nat.Prime 123693553652983828899324837315688839595776601244472001923061 := ecPrime123693553652983828899324837315688839595776601244472001923061

end TailCertificate.DNew.P2163F3

public theorem TailCertificate.DNew.prime_123693553652983828899324837315688839595776601244472001923061 : Nat.Prime 123693553652983828899324837315688839595776601244472001923061 := TailCertificate.DNew.P2163F3.primeLeaf

#print axioms TailCertificate.DNew.prime_123693553652983828899324837315688839595776601244472001923061

