module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1788F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime859 : Nat.Prime 859 := by norm_num

private theorem ecPrime21467 : Nat.Prime 21467 := by norm_num

private theorem ecPrime548705192669 : Nat.Prime 548705192669 := by
  refine fastPratt 548705192669 2 39 [2, 2, 43, 173, 859, 21467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime173 | exact ecPrime859 | exact ecPrime21467

public theorem primeLeaf : Nat.Prime 548705192669 := ecPrime548705192669

end TailCertificate.DNew.P1788F0

public theorem TailCertificate.DNew.prime_548705192669 : Nat.Prime 548705192669 := TailCertificate.DNew.P1788F0.primeLeaf

#print axioms TailCertificate.DNew.prime_548705192669


namespace TailCertificate.DNew.P1788F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime4691 : Nat.Prime 4691 := by norm_num

private theorem ecPrime12323 : Nat.Prime 12323 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime75983 : Nat.Prime 75983 := by norm_num

private theorem ecPrime32976623 : Nat.Prime 32976623 := by
  refine fastPratt 32976623 5 25 [2, 7, 31, 75983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime31 | exact ecPrime75983

private theorem ecPrime13718275169 : Nat.Prime 13718275169 := by
  refine fastPratt 13718275169 3 34 [2, 2, 2, 2, 2, 13, 32976623] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime32976623

private theorem ecPrime130054456772724461189 : Nat.Prime 130054456772724461189 := by
  refine fastPratt 130054456772724461189 2 67 [2, 2, 41, 4691, 12323, 13718275169] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime4691 | exact ecPrime12323 | exact ecPrime13718275169

public theorem primeLeaf : Nat.Prime 130054456772724461189 := ecPrime130054456772724461189

end TailCertificate.DNew.P1788F1

public theorem TailCertificate.DNew.prime_130054456772724461189 : Nat.Prime 130054456772724461189 := TailCertificate.DNew.P1788F1.primeLeaf

#print axioms TailCertificate.DNew.prime_130054456772724461189


namespace TailCertificate.DNew.P1788F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1973 : Nat.Prime 1973 := by norm_num

private theorem ecPrime214283 : Nat.Prime 214283 := by norm_num

private theorem ecPrime6442560717993168556165949 : Nat.Prime 6442560717993168556165949 := by
  refine blsCheck 6442560717993168556165949 6252406690750064909717678 32131307284 7912950787 6240 7912950786 35 [2, 2, 19, 1973, 214283] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime1973 | exact ecPrime214283

public theorem primeLeaf : Nat.Prime 6442560717993168556165949 := ecPrime6442560717993168556165949

end TailCertificate.DNew.P1788F2

public theorem TailCertificate.DNew.prime_6442560717993168556165949 : Nat.Prime 6442560717993168556165949 := TailCertificate.DNew.P1788F2.primeLeaf

#print axioms TailCertificate.DNew.prime_6442560717993168556165949


namespace TailCertificate.DNew.P1788F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime8969 : Nat.Prime 8969 := by norm_num

private theorem ecPrime179957 : Nat.Prime 179957 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime907 : Nat.Prime 907 := by norm_num

private theorem ecPrime2104241 : Nat.Prime 2104241 := by
  refine fastPratt 2104241 3 22 [2, 2, 2, 2, 5, 29, 907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime907

private theorem ecPrime12625447 : Nat.Prime 12625447 := by
  refine fastPratt 12625447 3 24 [2, 3, 2104241] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2104241

private theorem ecPrime160146744869701003685748223445093938851354208253635717 : Nat.Prime 160146744869701003685748223445093938851354208253635717 := by
  refine blsCheck 160146744869701003685748223445093938851354208253635717 114596802679856807141525757301521576637276321167394484 4646162323463582028 3413760875575624427 7418726459122140 3413760875575624426 63 [2, 2, 3, 19, 8969, 179957, 12625447] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime8969 | exact ecPrime179957 | exact ecPrime12625447

public theorem primeLeaf : Nat.Prime 160146744869701003685748223445093938851354208253635717 := ecPrime160146744869701003685748223445093938851354208253635717

end TailCertificate.DNew.P1788F3

public theorem TailCertificate.DNew.prime_160146744869701003685748223445093938851354208253635717 : Nat.Prime 160146744869701003685748223445093938851354208253635717 := TailCertificate.DNew.P1788F3.primeLeaf

#print axioms TailCertificate.DNew.prime_160146744869701003685748223445093938851354208253635717

