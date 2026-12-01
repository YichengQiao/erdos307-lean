module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2383F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime115327 : Nat.Prime 115327 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17707 : Nat.Prime 17707 := by norm_num

private theorem ecPrime329789 : Nat.Prime 329789 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime8017 : Nat.Prime 8017 := by norm_num

private theorem ecPrime1186517 : Nat.Prime 1186517 := by
  refine fastPratt 1186517 2 21 [2, 2, 37, 8017] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime8017

private theorem ecPrime7119103 : Nat.Prime 7119103 := by
  refine fastPratt 7119103 3 23 [2, 3, 1186517] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1186517

private theorem ecPrime9312246164937132257 : Nat.Prime 9312246164937132257 := by
  refine fastPratt 9312246164937132257 3 64 [2, 2, 2, 2, 2, 7, 17707, 329789, 7119103] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17707 | exact ecPrime329789 | exact ecPrime7119103

private theorem ecPrime2147906826927409303606079 : Nat.Prime 2147906826927409303606079 := by
  refine fastPratt 2147906826927409303606079 11 81 [2, 115327, 9312246164937132257] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime115327 | exact ecPrime9312246164937132257

private theorem ecPrime35466237526225382421143576449 : Nat.Prime 35466237526225382421143576449 := by
  refine fastPratt 35466237526225382421143576449 14 95 [2, 2, 2, 2, 2, 2, 2, 3, 43, 2147906826927409303606079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime2147906826927409303606079

public theorem primeLeaf : Nat.Prime 35466237526225382421143576449 := ecPrime35466237526225382421143576449

end TailCertificate.DNew.P2383F0

public theorem TailCertificate.DNew.prime_35466237526225382421143576449 : Nat.Prime 35466237526225382421143576449 := TailCertificate.DNew.P2383F0.primeLeaf

#print axioms TailCertificate.DNew.prime_35466237526225382421143576449


namespace TailCertificate.DNew.P2383F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime35491 : Nat.Prime 35491 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime39510551 : Nat.Prime 39510551 := by
  refine fastPratt 39510551 22 26 [2, 5, 5, 17, 23, 43, 47] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime23 | exact ecPrime43 | exact ecPrime47

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime40471 : Nat.Prime 40471 := by norm_num

private theorem ecPrime108300397 : Nat.Prime 108300397 := by
  refine fastPratt 108300397 2 27 [2, 2, 3, 223, 40471] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime223 | exact ecPrime40471

private theorem ecPrime322301981473 : Nat.Prime 322301981473 := by
  refine fastPratt 322301981473 5 39 [2, 2, 2, 2, 2, 3, 31, 108300397] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime108300397

private theorem ecPrime19103462687548564925704278577434844212662167530271346398685465830686607949546552457127 : Nat.Prime 19103462687548564925704278577434844212662167530271346398685465830686607949546552457127 := by
  refine blsCheck 19103462687548564925704278577434844212662167530271346398685465830686607949546552457127 9169087578763773201506200142286439595997557849005803213199074724645506160359336692756 60940582371797747514253208334 10536121772947303913918867231 5143975531228030615741071437 10536121772947303913918867230 96 [2, 3, 3, 3, 11, 227, 35491, 39510551, 322301981473] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime227 | exact ecPrime35491 | exact ecPrime39510551 | exact ecPrime322301981473

public theorem primeLeaf : Nat.Prime 19103462687548564925704278577434844212662167530271346398685465830686607949546552457127 := ecPrime19103462687548564925704278577434844212662167530271346398685465830686607949546552457127

end TailCertificate.DNew.P2383F1

public theorem TailCertificate.DNew.prime_19103462687548564925704278577434844212662167530271346398685465830686607949546552457127 : Nat.Prime 19103462687548564925704278577434844212662167530271346398685465830686607949546552457127 := TailCertificate.DNew.P2383F1.primeLeaf

#print axioms TailCertificate.DNew.prime_19103462687548564925704278577434844212662167530271346398685465830686607949546552457127

