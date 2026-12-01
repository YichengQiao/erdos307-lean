module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1128F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime453311 : Nat.Prime 453311 := by norm_num

public theorem primeLeaf : Nat.Prime 453311 := ecPrime453311

end TailCertificate.DNew.P1128F0

public theorem TailCertificate.DNew.prime_453311 : Nat.Prime 453311 := TailCertificate.DNew.P1128F0.primeLeaf

#print axioms TailCertificate.DNew.prime_453311


namespace TailCertificate.DNew.P1128F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23027 : Nat.Prime 23027 := by norm_num

private theorem ecPrime1289513 : Nat.Prime 1289513 := by
  refine fastPratt 1289513 17 21 [2, 2, 2, 7, 23027] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23027

public theorem primeLeaf : Nat.Prime 1289513 := ecPrime1289513

end TailCertificate.DNew.P1128F1

public theorem TailCertificate.DNew.prime_1289513 : Nat.Prime 1289513 := TailCertificate.DNew.P1128F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1289513


namespace TailCertificate.DNew.P1128F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime1873 : Nat.Prime 1873 := by norm_num

private theorem ecPrime6188393 : Nat.Prime 6188393 := by
  refine fastPratt 6188393 3 23 [2, 2, 2, 7, 59, 1873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime59 | exact ecPrime1873

public theorem primeLeaf : Nat.Prime 6188393 := ecPrime6188393

end TailCertificate.DNew.P1128F2

public theorem TailCertificate.DNew.prime_6188393 : Nat.Prime 6188393 := TailCertificate.DNew.P1128F2.primeLeaf

#print axioms TailCertificate.DNew.prime_6188393


namespace TailCertificate.DNew.P1128F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime41597701 : Nat.Prime 41597701 := by
  refine fastPratt 41597701 6 26 [2, 2, 3, 5, 5, 313, 443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime313 | exact ecPrime443

private theorem ecPrime68412139977284715378556193587 : Nat.Prime 68412139977284715378556193587 := by
  refine blsCheck 68412139977284715378556193587 16182401102652042812347461046 6518442942102 472746377423 1610 472746377422 43 [2, 3, 7, 7, 13, 41, 41597701] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime41 | exact ecPrime41597701

public theorem primeLeaf : Nat.Prime 68412139977284715378556193587 := ecPrime68412139977284715378556193587

end TailCertificate.DNew.P1128F3

public theorem TailCertificate.DNew.prime_68412139977284715378556193587 : Nat.Prime 68412139977284715378556193587 := TailCertificate.DNew.P1128F3.primeLeaf

#print axioms TailCertificate.DNew.prime_68412139977284715378556193587


namespace TailCertificate.DNew.P1128F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime491 : Nat.Prime 491 := by norm_num

private theorem ecPrime13997 : Nat.Prime 13997 := by norm_num

private theorem ecPrime10679906959 : Nat.Prime 10679906959 := by
  refine fastPratt 10679906959 3 34 [2, 3, 7, 37, 491, 13997] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime37 | exact ecPrime491 | exact ecPrime13997

private theorem ecPrime911 : Nat.Prime 911 := by norm_num

private theorem ecPrime59747 : Nat.Prime 59747 := by norm_num

private theorem ecPrime29717625497560077823 : Nat.Prime 29717625497560077823 := by
  refine blsCheck 29717625497560077823 3870867882289816006 326577102 208838005 278 208838004 29 [2, 3, 911, 59747] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime911 | exact ecPrime59747

private theorem ecPrime240944024560711144802144884774431843822116705920618115067933533 : Nat.Prime 240944024560711144802144884774431843822116705920618115067933533 := by
  refine partialOrder 240944024560711144802144884774431843822116705920618115067933533 223672473957015117277420650060856962163472508737549251299208206 325368062802214846503876892053747148 118 [2, 2, 7, 19, 41, 47, 10679906959, 29717625497560077823] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime41 | exact ecPrime47 | exact ecPrime10679906959 | exact ecPrime29717625497560077823

public theorem primeLeaf : Nat.Prime 240944024560711144802144884774431843822116705920618115067933533 := ecPrime240944024560711144802144884774431843822116705920618115067933533

end TailCertificate.DNew.P1128F4

public theorem TailCertificate.DNew.prime_240944024560711144802144884774431843822116705920618115067933533 : Nat.Prime 240944024560711144802144884774431843822116705920618115067933533 := TailCertificate.DNew.P1128F4.primeLeaf

#print axioms TailCertificate.DNew.prime_240944024560711144802144884774431843822116705920618115067933533

