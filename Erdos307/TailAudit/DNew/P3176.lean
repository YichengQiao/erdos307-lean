module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3176F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime659 : Nat.Prime 659 := by norm_num

private theorem ecPrime761579941 : Nat.Prime 761579941 := by
  refine fastPratt 761579941 10 30 [2, 2, 3, 5, 11, 17, 103, 659] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime17 | exact ecPrime103 | exact ecPrime659

private theorem ecPrime1466102523989406790816291 : Nat.Prime 1466102523989406790816291 := by
  refine blsCheck 1466102523989406790816291 709801939853039029778501 891048530970 754319227387 1 754319227386 40 [2, 3, 3, 5, 13, 761579941] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime761579941

public theorem primeLeaf : Nat.Prime 1466102523989406790816291 := ecPrime1466102523989406790816291

end TailCertificate.DNew.P3176F0

public theorem TailCertificate.DNew.prime_1466102523989406790816291 : Nat.Prime 1466102523989406790816291 := TailCertificate.DNew.P3176F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1466102523989406790816291


namespace TailCertificate.DNew.P3176F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime9511 : Nat.Prime 9511 := by norm_num

private theorem ecPrime577 : Nat.Prime 577 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime3223853 : Nat.Prime 3223853 := by
  refine fastPratt 3223853 2 22 [2, 2, 877, 919] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime877 | exact ecPrime919

private theorem ecPrime9273354349900632486986965757 : Nat.Prime 9273354349900632486986965757 := by
  refine blsCheck 9273354349900632486986965757 9001896472687975033462880935 7440652724 5138840983 167499989 5138840982 33 [2, 2, 577, 3223853] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime577 | exact ecPrime3223853

private theorem ecPrime11293689318318480630665847193800967697 : Nat.Prime 11293689318318480630665847193800967697 := by
  refine fastPratt 11293689318318480630665847193800967697 3 124 [2, 2, 2, 2, 53, 151, 9511, 9273354349900632486986965757] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime151 | exact ecPrime9511 | exact ecPrime9273354349900632486986965757

public theorem primeLeaf : Nat.Prime 11293689318318480630665847193800967697 := ecPrime11293689318318480630665847193800967697

end TailCertificate.DNew.P3176F1

public theorem TailCertificate.DNew.prime_11293689318318480630665847193800967697 : Nat.Prime 11293689318318480630665847193800967697 := TailCertificate.DNew.P3176F1.primeLeaf

#print axioms TailCertificate.DNew.prime_11293689318318480630665847193800967697


namespace TailCertificate.DNew.P3176F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime134507 : Nat.Prime 134507 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime288191 : Nat.Prime 288191 := by norm_num

private theorem ecPrime2170654613 : Nat.Prime 2170654613 := by
  refine fastPratt 2170654613 2 32 [2, 2, 7, 269, 288191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime269 | exact ecPrime288191

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime2647 : Nat.Prime 2647 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime11941 : Nat.Prime 11941 := by norm_num

private theorem ecPrime1982207 : Nat.Prime 1982207 := by
  refine fastPratt 1982207 5 21 [2, 83, 11941] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime11941

private theorem ecPrime75323867 : Nat.Prime 75323867 := by
  refine fastPratt 75323867 2 27 [2, 19, 1982207] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime1982207

private theorem ecPrime168872369891834269920679515360162133 : Nat.Prime 168872369891834269920679515360162133 := by
  refine blsCheck 168872369891834269920679515360162133 25293275090551364299263213458523937 2392587311388 2299629420919 29500067365 2299629420918 42 [2, 2, 3, 2647, 75323867] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2647 | exact ecPrime75323867

private theorem ecPrime39542905638972368224015695780527491929376759134236807 : Nat.Prime 39542905638972368224015695780527491929376759134236807 := by
  refine fastPratt 39542905638972368224015695780527491929376759134236807 5 175 [2, 401, 134507, 2170654613, 168872369891834269920679515360162133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime401 | exact ecPrime134507 | exact ecPrime2170654613 | exact ecPrime168872369891834269920679515360162133

public theorem primeLeaf : Nat.Prime 39542905638972368224015695780527491929376759134236807 := ecPrime39542905638972368224015695780527491929376759134236807

end TailCertificate.DNew.P3176F2

public theorem TailCertificate.DNew.prime_39542905638972368224015695780527491929376759134236807 : Nat.Prime 39542905638972368224015695780527491929376759134236807 := TailCertificate.DNew.P3176F2.primeLeaf

#print axioms TailCertificate.DNew.prime_39542905638972368224015695780527491929376759134236807

