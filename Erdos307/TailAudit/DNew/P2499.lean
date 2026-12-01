module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2499F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime983 : Nat.Prime 983 := by norm_num

private theorem ecPrime88619417 : Nat.Prime 88619417 := by
  refine fastPratt 88619417 3 27 [2, 2, 2, 59, 191, 983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime191 | exact ecPrime983

public theorem primeLeaf : Nat.Prime 88619417 := ecPrime88619417

end TailCertificate.DNew.P2499F0

public theorem TailCertificate.DNew.prime_88619417 : Nat.Prime 88619417 := TailCertificate.DNew.P2499F0.primeLeaf

#print axioms TailCertificate.DNew.prime_88619417


namespace TailCertificate.DNew.P2499F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime937 : Nat.Prime 937 := by norm_num

private theorem ecPrime2339 : Nat.Prime 2339 := by norm_num

private theorem ecPrime157726922954063 : Nat.Prime 157726922954063 := by
  refine fastPratt 157726922954063 5 48 [2, 7, 11, 47, 61, 163, 937, 2339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime47 | exact ecPrime61 | exact ecPrime163 | exact ecPrime937 | exact ecPrime2339

private theorem ecPrime17450412124007146378433 : Nat.Prime 17450412124007146378433 := by
  refine fastPratt 17450412124007146378433 3 74 [2, 2, 2, 2, 2, 2, 13, 13, 53, 193, 157726922954063] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime53 | exact ecPrime193 | exact ecPrime157726922954063

public theorem primeLeaf : Nat.Prime 17450412124007146378433 := ecPrime17450412124007146378433

end TailCertificate.DNew.P2499F1

public theorem TailCertificate.DNew.prime_17450412124007146378433 : Nat.Prime 17450412124007146378433 := TailCertificate.DNew.P2499F1.primeLeaf

#print axioms TailCertificate.DNew.prime_17450412124007146378433


namespace TailCertificate.DNew.P2499F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime691333 : Nat.Prime 691333 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime7993 : Nat.Prime 7993 := by norm_num

private theorem ecPrime20078417 : Nat.Prime 20078417 := by
  refine fastPratt 20078417 3 25 [2, 2, 2, 2, 157, 7993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime157 | exact ecPrime7993

private theorem ecPrime51119649683 : Nat.Prime 51119649683 := by
  refine fastPratt 51119649683 2 36 [2, 19, 67, 20078417] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime67 | exact ecPrime20078417

private theorem ecPrime1635828789857 : Nat.Prime 1635828789857 := by
  refine fastPratt 1635828789857 3 41 [2, 2, 2, 2, 2, 51119649683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime51119649683

private theorem ecPrime62161494014567 : Nat.Prime 62161494014567 := by
  refine fastPratt 62161494014567 5 46 [2, 19, 1635828789857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime1635828789857

private theorem ecPrime343794337132581182489 : Nat.Prime 343794337132581182489 := by
  refine fastPratt 343794337132581182489 3 69 [2, 2, 2, 691333, 62161494014567] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime691333 | exact ecPrime62161494014567

private theorem ecPrime1543225395698078942281353157 : Nat.Prime 1543225395698078942281353157 := by
  refine fastPratt 1543225395698078942281353157 2 91 [2, 2, 3, 3, 3, 89, 467, 343794337132581182489] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime89 | exact ecPrime467 | exact ecPrime343794337132581182489

public theorem primeLeaf : Nat.Prime 1543225395698078942281353157 := ecPrime1543225395698078942281353157

end TailCertificate.DNew.P2499F2

public theorem TailCertificate.DNew.prime_1543225395698078942281353157 : Nat.Prime 1543225395698078942281353157 := TailCertificate.DNew.P2499F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1543225395698078942281353157


namespace TailCertificate.DNew.P2499F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31271 : Nat.Prime 31271 := by norm_num

private theorem ecPrime607 : Nat.Prime 607 := by norm_num

private theorem ecPrime68279 : Nat.Prime 68279 := by norm_num

private theorem ecPrime396197 : Nat.Prime 396197 := by norm_num

private theorem ecPrime98523147135247 : Nat.Prime 98523147135247 := by
  refine fastPratt 98523147135247 3 47 [2, 3, 607, 68279, 396197] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime607 | exact ecPrime68279 | exact ecPrime396197

private theorem ecPrime292040299390546483953328728365595772195364288142876976849 : Nat.Prime 292040299390546483953328728365595772195364288142876976849 := by
  refine blsCheck 292040299390546483953328728365595772195364288142876976849 138458649281548389575817745359481765038759346491631267649 1626724352387011118736 1275394714052416807957 110360802188301 1275394714052416807956 71 [2, 2, 2, 2, 3, 11, 31271, 98523147135247] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime31271 | exact ecPrime98523147135247

public theorem primeLeaf : Nat.Prime 292040299390546483953328728365595772195364288142876976849 := ecPrime292040299390546483953328728365595772195364288142876976849

end TailCertificate.DNew.P2499F3

public theorem TailCertificate.DNew.prime_292040299390546483953328728365595772195364288142876976849 : Nat.Prime 292040299390546483953328728365595772195364288142876976849 := TailCertificate.DNew.P2499F3.primeLeaf

#print axioms TailCertificate.DNew.prime_292040299390546483953328728365595772195364288142876976849

