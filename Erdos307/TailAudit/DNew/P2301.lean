module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2301F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime21727 : Nat.Prime 21727 := by norm_num

private theorem ecPrime10646231 : Nat.Prime 10646231 := by
  refine fastPratt 10646231 7 24 [2, 5, 7, 7, 21727] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime21727

private theorem ecPrime830406019 : Nat.Prime 830406019 := by
  refine fastPratt 830406019 3 30 [2, 3, 13, 10646231] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime10646231

private theorem ecPrime3321624077 : Nat.Prime 3321624077 := by
  refine fastPratt 3321624077 2 32 [2, 2, 830406019] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime830406019

public theorem primeLeaf : Nat.Prime 3321624077 := ecPrime3321624077

end TailCertificate.DNew.P2301F0

public theorem TailCertificate.DNew.prime_3321624077 : Nat.Prime 3321624077 := TailCertificate.DNew.P2301F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3321624077


namespace TailCertificate.DNew.P2301F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37643 : Nat.Prime 37643 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime11689 : Nat.Prime 11689 := by norm_num

private theorem ecPrime25715801 : Nat.Prime 25715801 := by
  refine fastPratt 25715801 3 25 [2, 2, 2, 5, 5, 11, 11689] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime11689

private theorem ecPrime42173913641 : Nat.Prime 42173913641 := by
  refine fastPratt 42173913641 6 36 [2, 2, 2, 5, 41, 25715801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime41 | exact ecPrime25715801

private theorem ecPrime19050631574257957 : Nat.Prime 19050631574257957 := by
  refine fastPratt 19050631574257957 2 55 [2, 2, 3, 37643, 42173913641] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37643 | exact ecPrime42173913641

public theorem primeLeaf : Nat.Prime 19050631574257957 := ecPrime19050631574257957

end TailCertificate.DNew.P2301F1

public theorem TailCertificate.DNew.prime_19050631574257957 : Nat.Prime 19050631574257957 := TailCertificate.DNew.P2301F1.primeLeaf

#print axioms TailCertificate.DNew.prime_19050631574257957


namespace TailCertificate.DNew.P2301F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime991 : Nat.Prime 991 := by norm_num

private theorem ecPrime62213 : Nat.Prime 62213 := by norm_num

private theorem ecPrime70593218781112660329371 : Nat.Prime 70593218781112660329371 := by
  refine blsCheck 70593218781112660329371 66701576788527727154831 616530830 455481829 185717 455481828 30 [2, 5, 991, 62213] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime991 | exact ecPrime62213

public theorem primeLeaf : Nat.Prime 70593218781112660329371 := ecPrime70593218781112660329371

end TailCertificate.DNew.P2301F2

public theorem TailCertificate.DNew.prime_70593218781112660329371 : Nat.Prime 70593218781112660329371 := TailCertificate.DNew.P2301F2.primeLeaf

#print axioms TailCertificate.DNew.prime_70593218781112660329371


namespace TailCertificate.DNew.P2301F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime120569 : Nat.Prime 120569 := by norm_num

private theorem ecPrime103794407093518655843783 : Nat.Prime 103794407093518655843783 := by
  refine partialOrder 103794407093518655843783 80271659436006218860322 347328182198 39 [2, 19, 41, 43, 43, 120569] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime41 | exact ecPrime43 | exact ecPrime120569

public theorem primeLeaf : Nat.Prime 103794407093518655843783 := ecPrime103794407093518655843783

end TailCertificate.DNew.P2301F3

public theorem TailCertificate.DNew.prime_103794407093518655843783 : Nat.Prime 103794407093518655843783 := TailCertificate.DNew.P2301F3.primeLeaf

#print axioms TailCertificate.DNew.prime_103794407093518655843783


namespace TailCertificate.DNew.P2301F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11833 : Nat.Prime 11833 := by norm_num

private theorem ecPrime3029249 : Nat.Prime 3029249 := by
  refine fastPratt 3029249 3 22 [2, 2, 2, 2, 2, 2, 2, 2, 11833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11833

private theorem ecPrime56313738911 : Nat.Prime 56313738911 := by
  refine fastPratt 56313738911 19 36 [2, 5, 11, 13, 13, 3029249] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime13 | exact ecPrime3029249

private theorem ecPrime109917665096409239184347989304817348509 : Nat.Prime 109917665096409239184347989304817348509 := by
  refine blsCheck 109917665096409239184347989304817348509 23321202784134672134284367090373545842 547594797170564 107755378935991 366563204 107755378935990 49 [2, 2, 11, 13, 17, 56313738911] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime17 | exact ecPrime56313738911

public theorem primeLeaf : Nat.Prime 109917665096409239184347989304817348509 := ecPrime109917665096409239184347989304817348509

end TailCertificate.DNew.P2301F4

public theorem TailCertificate.DNew.prime_109917665096409239184347989304817348509 : Nat.Prime 109917665096409239184347989304817348509 := TailCertificate.DNew.P2301F4.primeLeaf

#print axioms TailCertificate.DNew.prime_109917665096409239184347989304817348509

