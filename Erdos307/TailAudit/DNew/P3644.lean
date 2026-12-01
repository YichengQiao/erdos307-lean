module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3644F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime4019 : Nat.Prime 4019 := by norm_num

private theorem ecPrime2057729 : Nat.Prime 2057729 := by
  refine fastPratt 2057729 3 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 4019] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4019

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime46853 : Nat.Prime 46853 := by norm_num

private theorem ecPrime2061533 : Nat.Prime 2061533 := by
  refine fastPratt 2061533 2 21 [2, 2, 11, 46853] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime46853

private theorem ecPrime25452457431343 : Nat.Prime 25452457431343 := by
  refine fastPratt 25452457431343 5 45 [2, 3, 2057729, 2061533] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2057729 | exact ecPrime2061533

public theorem primeLeaf : Nat.Prime 25452457431343 := ecPrime25452457431343

end TailCertificate.DNew.P3644F0

public theorem TailCertificate.DNew.prime_25452457431343 : Nat.Prime 25452457431343 := TailCertificate.DNew.P3644F0.primeLeaf

#print axioms TailCertificate.DNew.prime_25452457431343


namespace TailCertificate.DNew.P3644F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1787 : Nat.Prime 1787 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime12601 : Nat.Prime 12601 := by norm_num

private theorem ecPrime13079839 : Nat.Prime 13079839 := by
  refine fastPratt 13079839 3 24 [2, 3, 173, 12601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime173 | exact ecPrime12601

private theorem ecPrime52319357 : Nat.Prime 52319357 := by
  refine fastPratt 52319357 2 26 [2, 2, 13079839] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13079839

private theorem ecPrime5048713311787 : Nat.Prime 5048713311787 := by
  refine fastPratt 5048713311787 3 43 [2, 3, 3, 3, 1787, 52319357] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1787 | exact ecPrime52319357

private theorem ecPrime1889 : Nat.Prime 1889 := by norm_num

private theorem ecPrime34667 : Nat.Prime 34667 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime3907 : Nat.Prime 3907 := by norm_num

private theorem ecPrime24707869 : Nat.Prime 24707869 := by
  refine fastPratt 24707869 2 25 [2, 2, 3, 17, 31, 3907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime31 | exact ecPrime3907

private theorem ecPrime88811 : Nat.Prime 88811 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime36373 : Nat.Prime 36373 := by norm_num

private theorem ecPrime3419063 : Nat.Prime 3419063 := by
  refine fastPratt 3419063 5 22 [2, 47, 36373] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime36373

private theorem ecPrime150438773 : Nat.Prime 150438773 := by
  refine fastPratt 150438773 2 28 [2, 2, 11, 3419063] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime3419063

private theorem ecPrime300877547 : Nat.Prime 300877547 := by
  refine fastPratt 300877547 2 29 [2, 150438773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime150438773

private theorem ecPrime3313433242500509 : Nat.Prime 3313433242500509 := by
  refine fastPratt 3313433242500509 2 52 [2, 2, 31, 88811, 300877547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime88811 | exact ecPrime300877547

private theorem ecPrime22791747240130817843537515895133749696969084804402872794566137626923767 : Nat.Prime 22791747240130817843537515895133749696969084804402872794566137626923767 := by
  refine blsCheck 22791747240130817843537515895133749696969084804402872794566137626923767 11894597093526168557483014450911800473050786376764640938539363283489522 10315352186489423909470446 3794615519848643296569905 214195084186005503546 3794615519848643296569904 84 [2, 3, 3, 7, 24707869, 3313433242500509] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime24707869 | exact ecPrime3313433242500509

private theorem ecPrime62686659691847471803388777310866905733693105385089528126583916966964779602470083 : Nat.Prime 62686659691847471803388777310866905733693105385089528126583916966964779602470083 := by
  refine fastPratt 62686659691847471803388777310866905733693105385089528126583916966964779602470083 5 266 [2, 3, 7, 1889, 34667, 22791747240130817843537515895133749696969084804402872794566137626923767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1889 | exact ecPrime34667 | exact ecPrime22791747240130817843537515895133749696969084804402872794566137626923767

private theorem ecPrime1338106922933521311989472833498299452607850064068436998327814847427259715776332619673697352461189 : Nat.Prime 1338106922933521311989472833498299452607850064068436998327814847427259715776332619673697352461189 := by
  refine fastPratt 1338106922933521311989472833498299452607850064068436998327814847427259715776332619673697352461189 3 320 [2, 2, 7, 151, 5048713311787, 62686659691847471803388777310866905733693105385089528126583916966964779602470083] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime151 | exact ecPrime5048713311787 | exact ecPrime62686659691847471803388777310866905733693105385089528126583916966964779602470083

public theorem primeLeaf : Nat.Prime 1338106922933521311989472833498299452607850064068436998327814847427259715776332619673697352461189 := ecPrime1338106922933521311989472833498299452607850064068436998327814847427259715776332619673697352461189

end TailCertificate.DNew.P3644F1

public theorem TailCertificate.DNew.prime_1338106922933521311989472833498299452607850064068436998327814847427259715776332619673697352461189 : Nat.Prime 1338106922933521311989472833498299452607850064068436998327814847427259715776332619673697352461189 := TailCertificate.DNew.P3644F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1338106922933521311989472833498299452607850064068436998327814847427259715776332619673697352461189

