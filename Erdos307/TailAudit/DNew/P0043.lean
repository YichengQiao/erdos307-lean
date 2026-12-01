module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0043F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime1811 : Nat.Prime 1811 := by norm_num

private theorem ecPrime2389 : Nat.Prime 2389 := by norm_num

private theorem ecPrime498227 : Nat.Prime 498227 := by norm_num

private theorem ecPrime51668980606010011 : Nat.Prime 51668980606010011 := by
  refine fastPratt 51668980606010011 2 56 [2, 3, 5, 17, 47, 1811, 2389, 498227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime47 | exact ecPrime1811 | exact ecPrime2389 | exact ecPrime498227

private theorem ecPrime265991912159739536629 : Nat.Prime 265991912159739536629 := by
  refine fastPratt 265991912159739536629 2 68 [2, 2, 3, 3, 11, 13, 51668980606010011] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime51668980606010011

public theorem primeLeaf : Nat.Prime 265991912159739536629 := ecPrime265991912159739536629

end TailCertificate.DNew.P0043F0

public theorem TailCertificate.DNew.prime_265991912159739536629 : Nat.Prime 265991912159739536629 := TailCertificate.DNew.P0043F0.primeLeaf

#print axioms TailCertificate.DNew.prime_265991912159739536629


namespace TailCertificate.DNew.P0043F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime803659 : Nat.Prime 803659 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime1596377 : Nat.Prime 1596377 := by
  refine fastPratt 1596377 3 21 [2, 2, 2, 31, 41, 157] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime41 | exact ecPrime157

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime27997 : Nat.Prime 27997 := by norm_num

private theorem ecPrime2351749 : Nat.Prime 2351749 := by
  refine fastPratt 2351749 2 22 [2, 2, 3, 7, 27997] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime27997

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime60029 : Nat.Prime 60029 := by norm_num

private theorem ecPrime11220260507 : Nat.Prime 11220260507 := by
  refine fastPratt 11220260507 5 34 [2, 7, 13, 13, 79, 60029] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime79 | exact ecPrime60029

private theorem ecPrime3087277207435679797960276490688212724270594020227354711684875776638059754574925153127 : Nat.Prime 3087277207435679797960276490688212724270594020227354711684875776638059754574925153127 := by
  refine blsCheck 3087277207435679797960276490688212724270594020227354711684875776638059754574925153127 2403972471514197157640837385677919140137441319316861595501361858728361695834323111665 5890476547892124925923062029926 3385722491776485998508484368085 88976386481310873770066 3385722491776485998508484368084 103 [2, 3, 29, 803659, 1596377, 2351749, 11220260507] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime803659 | exact ecPrime1596377 | exact ecPrime2351749 | exact ecPrime11220260507

public theorem primeLeaf : Nat.Prime 3087277207435679797960276490688212724270594020227354711684875776638059754574925153127 := ecPrime3087277207435679797960276490688212724270594020227354711684875776638059754574925153127

end TailCertificate.DNew.P0043F1

public theorem TailCertificate.DNew.prime_3087277207435679797960276490688212724270594020227354711684875776638059754574925153127 : Nat.Prime 3087277207435679797960276490688212724270594020227354711684875776638059754574925153127 := TailCertificate.DNew.P0043F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3087277207435679797960276490688212724270594020227354711684875776638059754574925153127

