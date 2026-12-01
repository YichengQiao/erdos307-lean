module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2820F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime40357 : Nat.Prime 40357 := by norm_num

public theorem primeLeaf : Nat.Prime 40357 := ecPrime40357

end TailCertificate.DNew.P2820F0

public theorem TailCertificate.DNew.prime_40357 : Nat.Prime 40357 := TailCertificate.DNew.P2820F0.primeLeaf

#print axioms TailCertificate.DNew.prime_40357


namespace TailCertificate.DNew.P2820F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime1597 : Nat.Prime 1597 := by norm_num

private theorem ecPrime6971 : Nat.Prime 6971 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime2957 : Nat.Prime 2957 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime1433 : Nat.Prime 1433 := by norm_num

private theorem ecPrime2549 : Nat.Prime 2549 := by norm_num

private theorem ecPrime431020607 : Nat.Prime 431020607 := by
  refine fastPratt 431020607 5 29 [2, 59, 1433, 2549] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime1433 | exact ecPrime2549

private theorem ecPrime2586123643 : Nat.Prime 2586123643 := by
  refine fastPratt 2586123643 3 32 [2, 3, 431020607] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime431020607

private theorem ecPrime321181039718743 : Nat.Prime 321181039718743 := by
  refine fastPratt 321181039718743 3 49 [2, 3, 7, 2957, 2586123643] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime2957 | exact ecPrime2586123643

private theorem ecPrime880678410908793307 : Nat.Prime 880678410908793307 := by
  refine fastPratt 880678410908793307 2 60 [2, 3, 457, 321181039718743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime457 | exact ecPrime321181039718743

private theorem ecPrime8372886800244454145085126287 : Nat.Prime 8372886800244454145085126287 := by
  refine fastPratt 8372886800244454145085126287 5 93 [2, 7, 61, 1597, 6971, 880678410908793307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime61 | exact ecPrime1597 | exact ecPrime6971 | exact ecPrime880678410908793307

public theorem primeLeaf : Nat.Prime 8372886800244454145085126287 := ecPrime8372886800244454145085126287

end TailCertificate.DNew.P2820F1

public theorem TailCertificate.DNew.prime_8372886800244454145085126287 : Nat.Prime 8372886800244454145085126287 := TailCertificate.DNew.P2820F1.primeLeaf

#print axioms TailCertificate.DNew.prime_8372886800244454145085126287


namespace TailCertificate.DNew.P2820F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime12941 : Nat.Prime 12941 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime5479 : Nat.Prime 5479 := by norm_num

private theorem ecPrime17497 : Nat.Prime 17497 := by norm_num

private theorem ecPrime44098388981 : Nat.Prime 44098388981 := by
  refine fastPratt 44098388981 2 36 [2, 2, 5, 23, 5479, 17497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime5479 | exact ecPrime17497

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1759 : Nat.Prime 1759 := by norm_num

private theorem ecPrime44453449 : Nat.Prime 44453449 := by
  refine fastPratt 44453449 11 26 [2, 2, 2, 3, 3, 3, 3, 3, 13, 1759] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1759

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime35809 : Nat.Prime 35809 := by norm_num

private theorem ecPrime1559625187 : Nat.Prime 1559625187 := by
  refine fastPratt 1559625187 3 31 [2, 3, 7, 17, 61, 35809] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime61 | exact ecPrime35809

private theorem ecPrime8319686245130395561 : Nat.Prime 8319686245130395561 := by
  refine fastPratt 8319686245130395561 7 63 [2, 2, 2, 3, 5, 44453449, 1559625187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime44453449 | exact ecPrime1559625187

private theorem ecPrime3803813084378501668237743336766920041436035655249596386080088899641029 : Nat.Prime 3803813084378501668237743336766920041436035655249596386080088899641029 := by
  refine blsCheck 3803813084378501668237743336766920041436035655249596386080088899641029 877214586793394377210485185498671194762523435326654434245362468625420 937757447167396339317295211299596 485766175366199872368255103767743 4325 485766175366199872368255103767742 110 [2, 2, 3, 3, 71, 44098388981, 8319686245130395561] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime44098388981 | exact ecPrime8319686245130395561

private theorem ecPrime89491313837144901581192309195361094881814754619715578781053098558562783333403 : Nat.Prime 89491313837144901581192309195361094881814754619715578781053098558562783333403 := by
  refine fastPratt 89491313837144901581192309195361094881814754619715578781053098558562783333403 2 256 [2, 3, 3, 101, 12941, 3803813084378501668237743336766920041436035655249596386080088899641029] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime101 | exact ecPrime12941 | exact ecPrime3803813084378501668237743336766920041436035655249596386080088899641029

public theorem primeLeaf : Nat.Prime 89491313837144901581192309195361094881814754619715578781053098558562783333403 := ecPrime89491313837144901581192309195361094881814754619715578781053098558562783333403

end TailCertificate.DNew.P2820F2

public theorem TailCertificate.DNew.prime_89491313837144901581192309195361094881814754619715578781053098558562783333403 : Nat.Prime 89491313837144901581192309195361094881814754619715578781053098558562783333403 := TailCertificate.DNew.P2820F2.primeLeaf

#print axioms TailCertificate.DNew.prime_89491313837144901581192309195361094881814754619715578781053098558562783333403

