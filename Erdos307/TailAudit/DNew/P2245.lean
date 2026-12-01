module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2245F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7253 : Nat.Prime 7253 := by norm_num

private theorem ecPrime13055401 : Nat.Prime 13055401 := by
  refine fastPratt 13055401 11 24 [2, 2, 2, 3, 3, 5, 5, 7253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7253

public theorem primeLeaf : Nat.Prime 13055401 := ecPrime13055401

end TailCertificate.DNew.P2245F0

public theorem TailCertificate.DNew.prime_13055401 : Nat.Prime 13055401 := TailCertificate.DNew.P2245F0.primeLeaf

#print axioms TailCertificate.DNew.prime_13055401


namespace TailCertificate.DNew.P2245F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime84481 : Nat.Prime 84481 := by norm_num

private theorem ecPrime1135583477334055500499391 : Nat.Prime 1135583477334055500499391 := by
  refine blsCheck 1135583477334055500499391 53507720249563822665851 193461490 45580791 30341008 45580789 28 [2, 5, 229, 84481] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime229 | exact ecPrime84481

public theorem primeLeaf : Nat.Prime 1135583477334055500499391 := ecPrime1135583477334055500499391

end TailCertificate.DNew.P2245F1

public theorem TailCertificate.DNew.prime_1135583477334055500499391 : Nat.Prime 1135583477334055500499391 := TailCertificate.DNew.P2245F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1135583477334055500499391


namespace TailCertificate.DNew.P2245F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime2791 : Nat.Prime 2791 := by norm_num

private theorem ecPrime7703161 : Nat.Prime 7703161 := by
  refine fastPratt 7703161 13 23 [2, 2, 2, 3, 5, 23, 2791] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime2791

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime147661 : Nat.Prime 147661 := by norm_num

private theorem ecPrime316880507 : Nat.Prime 316880507 := by
  refine fastPratt 316880507 2 29 [2, 29, 37, 147661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime37 | exact ecPrime147661

private theorem ecPrime751006801591 : Nat.Prime 751006801591 := by
  refine fastPratt 751006801591 12 40 [2, 3, 5, 79, 316880507] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime79 | exact ecPrime316880507

private theorem ecPrime165221496350021 : Nat.Prime 165221496350021 := by
  refine fastPratt 165221496350021 2 48 [2, 2, 5, 11, 751006801591] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime751006801591

private theorem ecPrime7930631824801009 : Nat.Prime 7930631824801009 := by
  refine fastPratt 7930631824801009 17 53 [2, 2, 2, 2, 3, 165221496350021] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime165221496350021

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime3929 : Nat.Prime 3929 := by norm_num

private theorem ecPrime65921 : Nat.Prime 65921 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime3299 : Nat.Prime 3299 := by norm_num

private theorem ecPrime1827647 : Nat.Prime 1827647 := by
  refine fastPratt 1827647 5 21 [2, 277, 3299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime277 | exact ecPrime3299

private theorem ecPrime347086008543691944382138293671810819841097846688264401 : Nat.Prime 347086008543691944382138293671810819841097846688264401 := by
  refine blsCheck 347086008543691944382138293671810819841097846688264401 110460150484509332300277486837598972618422745669200875 9656690247151669200 8554745115026282257 3722035449459092 8554745115026282256 64 [2, 2, 2, 2, 3, 5, 5, 17, 3929, 65921, 1827647] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime3929 | exact ecPrime65921 | exact ecPrime1827647

private theorem ecPrime2502049386865934460802844742340087929292479957744210481451771477835242097395783 : Nat.Prime 2502049386865934460802844742340087929292479957744210481451771477835242097395783 := by
  refine fastPratt 2502049386865934460802844742340087929292479957744210481451771477835242097395783 5 261 [2, 59, 7703161, 7930631824801009, 347086008543691944382138293671810819841097846688264401] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime7703161 | exact ecPrime7930631824801009 | exact ecPrime347086008543691944382138293671810819841097846688264401

public theorem primeLeaf : Nat.Prime 2502049386865934460802844742340087929292479957744210481451771477835242097395783 := ecPrime2502049386865934460802844742340087929292479957744210481451771477835242097395783

end TailCertificate.DNew.P2245F2

public theorem TailCertificate.DNew.prime_2502049386865934460802844742340087929292479957744210481451771477835242097395783 : Nat.Prime 2502049386865934460802844742340087929292479957744210481451771477835242097395783 := TailCertificate.DNew.P2245F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2502049386865934460802844742340087929292479957744210481451771477835242097395783

