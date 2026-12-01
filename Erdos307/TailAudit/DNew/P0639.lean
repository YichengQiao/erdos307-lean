module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0639F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime46649 : Nat.Prime 46649 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime2837 : Nat.Prime 2837 := by norm_num

private theorem ecPrime2184491 : Nat.Prime 2184491 := by
  refine fastPratt 2184491 6 22 [2, 5, 7, 11, 2837] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime2837

private theorem ecPrime152856480988501 : Nat.Prime 152856480988501 := by
  refine fastPratt 152856480988501 7 48 [2, 2, 3, 5, 5, 5, 46649, 2184491] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime46649 | exact ecPrime2184491

public theorem primeLeaf : Nat.Prime 152856480988501 := ecPrime152856480988501

end TailCertificate.DNew.P0639F0

public theorem TailCertificate.DNew.prime_152856480988501 : Nat.Prime 152856480988501 := TailCertificate.DNew.P0639F0.primeLeaf

#print axioms TailCertificate.DNew.prime_152856480988501


namespace TailCertificate.DNew.P0639F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime659 : Nat.Prime 659 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime431 : Nat.Prime 431 := by norm_num

private theorem ecPrime22571 : Nat.Prime 22571 := by norm_num

private theorem ecPrime1083409 : Nat.Prime 1083409 := by
  refine fastPratt 1083409 7 21 [2, 2, 2, 2, 3, 22571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime22571

private theorem ecPrime4631202949123 : Nat.Prime 4631202949123 := by
  refine fastPratt 4631202949123 2 43 [2, 3, 3, 19, 29, 431, 1083409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime29 | exact ecPrime431 | exact ecPrime1083409

private theorem ecPrime18311776460832343 : Nat.Prime 18311776460832343 := by
  refine fastPratt 18311776460832343 3 55 [2, 3, 659, 4631202949123] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime659 | exact ecPrime4631202949123

public theorem primeLeaf : Nat.Prime 18311776460832343 := ecPrime18311776460832343

end TailCertificate.DNew.P0639F1

public theorem TailCertificate.DNew.prime_18311776460832343 : Nat.Prime 18311776460832343 := TailCertificate.DNew.P0639F1.primeLeaf

#print axioms TailCertificate.DNew.prime_18311776460832343


namespace TailCertificate.DNew.P0639F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1621 : Nat.Prime 1621 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime739 : Nat.Prime 739 := by norm_num

private theorem ecPrime18839 : Nat.Prime 18839 := by norm_num

private theorem ecPrime9856790869 : Nat.Prime 9856790869 := by
  refine fastPratt 9856790869 2 34 [2, 2, 3, 59, 739, 18839] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime739 | exact ecPrime18839

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime8389 : Nat.Prime 8389 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime5099 : Nat.Prime 5099 := by norm_num

private theorem ecPrime2304749 : Nat.Prime 2304749 := by
  refine fastPratt 2304749 2 22 [2, 2, 113, 5099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime113 | exact ecPrime5099

private theorem ecPrime812050653163 : Nat.Prime 812050653163 := by
  refine fastPratt 812050653163 2 40 [2, 3, 7, 8389, 2304749] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime8389 | exact ecPrime2304749

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime593 : Nat.Prime 593 := by norm_num

private theorem ecPrime1567 : Nat.Prime 1567 := by norm_num

private theorem ecPrime4219 : Nat.Prime 4219 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime61283 : Nat.Prime 61283 := by norm_num

private theorem ecPrime4785221773 : Nat.Prime 4785221773 := by
  refine fastPratt 4785221773 2 33 [2, 2, 3, 3, 3, 3, 241, 61283] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime241 | exact ecPrime61283

private theorem ecPrime91564532134399516940412199059616306108400889557784979 : Nat.Prime 91564532134399516940412199059616306108400889557784979 := by
  refine blsCheck 91564532134399516940412199059616306108400889557784979 7121385900540712736083011069345794428908952254787709 1913530800566733228294 608383773113972934715 25006698988 608383773113972934714 71 [2, 3, 17, 593, 1567, 4219, 4785221773] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime593 | exact ecPrime1567 | exact ecPrime4219 | exact ecPrime4785221773

private theorem ecPrime11880342406662118122268157941099665068794505636252508703160271512325782836824731 : Nat.Prime 11880342406662118122268157941099665068794505636252508703160271512325782836824731 := by
  refine fastPratt 11880342406662118122268157941099665068794505636252508703160271512325782836824731 2 263 [2, 5, 1621, 9856790869, 812050653163, 91564532134399516940412199059616306108400889557784979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1621 | exact ecPrime9856790869 | exact ecPrime812050653163 | exact ecPrime91564532134399516940412199059616306108400889557784979

public theorem primeLeaf : Nat.Prime 11880342406662118122268157941099665068794505636252508703160271512325782836824731 := ecPrime11880342406662118122268157941099665068794505636252508703160271512325782836824731

end TailCertificate.DNew.P0639F2

public theorem TailCertificate.DNew.prime_11880342406662118122268157941099665068794505636252508703160271512325782836824731 : Nat.Prime 11880342406662118122268157941099665068794505636252508703160271512325782836824731 := TailCertificate.DNew.P0639F2.primeLeaf

#print axioms TailCertificate.DNew.prime_11880342406662118122268157941099665068794505636252508703160271512325782836824731

