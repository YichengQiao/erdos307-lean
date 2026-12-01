module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3499F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime277063 : Nat.Prime 277063 := by norm_num

public theorem primeLeaf : Nat.Prime 277063 := ecPrime277063

end TailCertificate.DNew.P3499F0

public theorem TailCertificate.DNew.prime_277063 : Nat.Prime 277063 := TailCertificate.DNew.P3499F0.primeLeaf

#print axioms TailCertificate.DNew.prime_277063


namespace TailCertificate.DNew.P3499F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime863 : Nat.Prime 863 := by norm_num

private theorem ecPrime16339 : Nat.Prime 16339 := by norm_num

private theorem ecPrime375159419543 : Nat.Prime 375159419543 := by
  refine fastPratt 375159419543 5 39 [2, 53, 251, 863, 16339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime251 | exact ecPrime863 | exact ecPrime16339

public theorem primeLeaf : Nat.Prime 375159419543 := ecPrime375159419543

end TailCertificate.DNew.P3499F1

public theorem TailCertificate.DNew.prime_375159419543 : Nat.Prime 375159419543 := TailCertificate.DNew.P3499F1.primeLeaf

#print axioms TailCertificate.DNew.prime_375159419543


namespace TailCertificate.DNew.P3499F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime563 : Nat.Prime 563 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime12133243 : Nat.Prime 12133243 := by
  refine fastPratt 12133243 2 24 [2, 3, 3, 11, 233, 263] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime233 | exact ecPrime263

private theorem ecPrime13662031619 : Nat.Prime 13662031619 := by
  refine fastPratt 13662031619 2 34 [2, 563, 12133243] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime563 | exact ecPrime12133243

private theorem ecPrime422296254772781272727627989 : Nat.Prime 422296254772781272727627989 := by
  refine blsCheck 422296254772781272727627989 53927586431763879645086295 9344829627396 7811045746469 4 7811045746468 44 [2, 2, 3, 3, 19, 13662031619] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime13662031619

private theorem ecPrime2054048983214808110547182538497 : Nat.Prime 2054048983214808110547182538497 := by
  refine fastPratt 2054048983214808110547182538497 3 101 [2, 2, 2, 2, 2, 2, 2, 2, 19, 422296254772781272727627989] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime422296254772781272727627989

public theorem primeLeaf : Nat.Prime 2054048983214808110547182538497 := ecPrime2054048983214808110547182538497

end TailCertificate.DNew.P3499F2

public theorem TailCertificate.DNew.prime_2054048983214808110547182538497 : Nat.Prime 2054048983214808110547182538497 := TailCertificate.DNew.P3499F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2054048983214808110547182538497


namespace TailCertificate.DNew.P3499F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime751 : Nat.Prime 751 := by norm_num

private theorem ecPrime791431 : Nat.Prime 791431 := by norm_num

private theorem ecPrime99720307 : Nat.Prime 99720307 := by
  refine fastPratt 99720307 5 27 [2, 3, 3, 7, 791431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime791431

private theorem ecPrime3444937725623 : Nat.Prime 3444937725623 := by
  refine fastPratt 3444937725623 7 42 [2, 23, 751, 99720307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime751 | exact ecPrime99720307

private theorem ecPrime821 : Nat.Prime 821 := by norm_num

private theorem ecPrime7649 : Nat.Prime 7649 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime1619 : Nat.Prime 1619 := by norm_num

private theorem ecPrime11919079 : Nat.Prime 11919079 := by
  refine fastPratt 11919079 7 24 [2, 3, 3, 409, 1619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime409 | exact ecPrime1619

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime4679 : Nat.Prime 4679 := by norm_num

private theorem ecPrime4967 : Nat.Prime 4967 := by norm_num

private theorem ecPrime2184615743 : Nat.Prime 2184615743 := by
  refine fastPratt 2184615743 5 32 [2, 47, 4679, 4967] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime4679 | exact ecPrime4967

private theorem ecPrime597728124218180155137241310464641582261526580297 : Nat.Prime 597728124218180155137241310464641582261526580297 := by
  refine partialOrder 597728124218180155137241310464641582261526580297 95027137083860394663778676215602333739825560049 1308144026287913787046504 81 [2, 2, 2, 821, 7649, 11919079, 2184615743] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime821 | exact ecPrime7649 | exact ecPrime11919079 | exact ecPrime2184615743

private theorem ecPrime2446451440836493895214466908736747757196572346667595193427966430977 : Nat.Prime 2446451440836493895214466908736747757196572346667595193427966430977 := by
  refine fastPratt 2446451440836493895214466908736747757196572346667595193427966430977 10 221 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 17, 3444937725623, 597728124218180155137241310464641582261526580297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime17 | exact ecPrime3444937725623 | exact ecPrime597728124218180155137241310464641582261526580297

public theorem primeLeaf : Nat.Prime 2446451440836493895214466908736747757196572346667595193427966430977 := ecPrime2446451440836493895214466908736747757196572346667595193427966430977

end TailCertificate.DNew.P3499F3

public theorem TailCertificate.DNew.prime_2446451440836493895214466908736747757196572346667595193427966430977 : Nat.Prime 2446451440836493895214466908736747757196572346667595193427966430977 := TailCertificate.DNew.P3499F3.primeLeaf

#print axioms TailCertificate.DNew.prime_2446451440836493895214466908736747757196572346667595193427966430977

