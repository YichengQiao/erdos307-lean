module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2802F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime187193 : Nat.Prime 187193 := by norm_num

private theorem ecPrime8753144681 : Nat.Prime 8753144681 := by
  refine fastPratt 8753144681 6 34 [2, 2, 2, 5, 7, 167, 187193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime167 | exact ecPrime187193

private theorem ecPrime18115989567223608191 : Nat.Prime 18115989567223608191 := by
  refine fastPratt 18115989567223608191 17 64 [2, 5, 13, 19, 41, 107, 191, 8753144681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime19 | exact ecPrime41 | exact ecPrime107 | exact ecPrime191 | exact ecPrime8753144681

public theorem primeLeaf : Nat.Prime 18115989567223608191 := ecPrime18115989567223608191

end TailCertificate.DNew.P2802F0

public theorem TailCertificate.DNew.prime_18115989567223608191 : Nat.Prime 18115989567223608191 := TailCertificate.DNew.P2802F0.primeLeaf

#print axioms TailCertificate.DNew.prime_18115989567223608191


namespace TailCertificate.DNew.P2802F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime34039 : Nat.Prime 34039 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime383 : Nat.Prime 383 := by norm_num

private theorem ecPrime620351 : Nat.Prime 620351 := by norm_num

private theorem ecPrime20199156262799892453859867453 : Nat.Prime 20199156262799892453859867453 := by
  refine blsCheck 20199156262799892453859867453 6700254442443745650268926263 8553399588 2911322243 276093197 2911322242 33 [2, 2, 3, 3, 383, 620351] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime383 | exact ecPrime620351

private theorem ecPrime2750236320117782156947744112930669 : Nat.Prime 2750236320117782156947744112930669 := by
  refine fastPratt 2750236320117782156947744112930669 2 112 [2, 2, 34039, 20199156262799892453859867453] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime34039 | exact ecPrime20199156262799892453859867453

public theorem primeLeaf : Nat.Prime 2750236320117782156947744112930669 := ecPrime2750236320117782156947744112930669

end TailCertificate.DNew.P2802F1

public theorem TailCertificate.DNew.prime_2750236320117782156947744112930669 : Nat.Prime 2750236320117782156947744112930669 := TailCertificate.DNew.P2802F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2750236320117782156947744112930669


namespace TailCertificate.DNew.P2802F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime6947861 : Nat.Prime 6947861 := by
  refine fastPratt 6947861 2 23 [2, 2, 5, 37, 41, 229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime41 | exact ecPrime229

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime112559 : Nat.Prime 112559 := by norm_num

private theorem ecPrime106255697 : Nat.Prime 106255697 := by
  refine fastPratt 106255697 3 27 [2, 2, 2, 2, 59, 112559] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime112559

private theorem ecPrime1487579759 : Nat.Prime 1487579759 := by
  refine fastPratt 1487579759 7 31 [2, 7, 106255697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime106255697

private theorem ecPrime2975159519 : Nat.Prime 2975159519 := by
  refine fastPratt 2975159519 13 32 [2, 1487579759] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1487579759

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime14747 : Nat.Prime 14747 := by norm_num

private theorem ecPrime463 : Nat.Prime 463 := by norm_num

private theorem ecPrime751 : Nat.Prime 751 := by norm_num

private theorem ecPrime1847 : Nat.Prime 1847 := by norm_num

private theorem ecPrime1284451823 : Nat.Prime 1284451823 := by
  refine fastPratt 1284451823 5 31 [2, 463, 751, 1847] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime463 | exact ecPrime751 | exact ecPrime1847

private theorem ecPrime91488947293162231 : Nat.Prime 91488947293162231 := by
  refine fastPratt 91488947293162231 3 57 [2, 3, 5, 7, 23, 14747, 1284451823] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime23 | exact ecPrime14747 | exact ecPrime1284451823

private theorem ecPrime11822524363366431969968405370728011531898383613474277750236591 : Nat.Prime 11822524363366431969968405370728011531898383613474277750236591 := by
  refine partialOrder 11822524363366431969968405370728011531898383613474277750236591 9321454003752843442248065946020918713139894985211326572588035 132381728704140118452421988615410030 117 [2, 5, 7, 6947861, 2975159519, 91488947293162231] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime6947861 | exact ecPrime2975159519 | exact ecPrime91488947293162231

public theorem primeLeaf : Nat.Prime 11822524363366431969968405370728011531898383613474277750236591 := ecPrime11822524363366431969968405370728011531898383613474277750236591

end TailCertificate.DNew.P2802F2

public theorem TailCertificate.DNew.prime_11822524363366431969968405370728011531898383613474277750236591 : Nat.Prime 11822524363366431969968405370728011531898383613474277750236591 := TailCertificate.DNew.P2802F2.primeLeaf

#print axioms TailCertificate.DNew.prime_11822524363366431969968405370728011531898383613474277750236591

