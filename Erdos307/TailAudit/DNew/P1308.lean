module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1308F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime657289 : Nat.Prime 657289 := by norm_num

public theorem primeLeaf : Nat.Prime 657289 := ecPrime657289

end TailCertificate.DNew.P1308F0

public theorem TailCertificate.DNew.prime_657289 : Nat.Prime 657289 := TailCertificate.DNew.P1308F0.primeLeaf

#print axioms TailCertificate.DNew.prime_657289


namespace TailCertificate.DNew.P1308F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime20177 : Nat.Prime 20177 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime1621439 : Nat.Prime 1621439 := by
  refine fastPratt 1621439 7 21 [2, 7, 13, 59, 151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime59 | exact ecPrime151

private theorem ecPrime286001302453627 : Nat.Prime 286001302453627 := by
  refine fastPratt 286001302453627 13 49 [2, 3, 31, 47, 20177, 1621439] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime47 | exact ecPrime20177 | exact ecPrime1621439

private theorem ecPrime285004761505450168988556177419 : Nat.Prime 285004761505450168988556177419 := by
  refine partialOrder 285004761505450168988556177419 145722010548672910348446240833 572002604907254 50 [2, 286001302453627] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime286001302453627

private theorem ecPrime555759284935627829527684545967051 : Nat.Prime 555759284935627829527684545967051 := by
  refine fastPratt 555759284935627829527684545967051 3 109 [2, 3, 5, 5, 13, 285004761505450168988556177419] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime285004761505450168988556177419

public theorem primeLeaf : Nat.Prime 555759284935627829527684545967051 := ecPrime555759284935627829527684545967051

end TailCertificate.DNew.P1308F1

public theorem TailCertificate.DNew.prime_555759284935627829527684545967051 : Nat.Prime 555759284935627829527684545967051 := TailCertificate.DNew.P1308F1.primeLeaf

#print axioms TailCertificate.DNew.prime_555759284935627829527684545967051


namespace TailCertificate.DNew.P1308F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime453823 : Nat.Prime 453823 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime3451961 : Nat.Prime 3451961 := by
  refine fastPratt 3451961 3 22 [2, 2, 2, 5, 211, 409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime211 | exact ecPrime409

private theorem ecPrime5902853311 : Nat.Prime 5902853311 := by
  refine fastPratt 5902853311 11 33 [2, 3, 3, 5, 19, 3451961] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime3451961

private theorem ecPrime165279892709 : Nat.Prime 165279892709 := by
  refine fastPratt 165279892709 3 38 [2, 2, 7, 5902853311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime5902853311

private theorem ecPrime166297 : Nat.Prime 166297 := by norm_num

private theorem ecPrime1723 : Nat.Prime 1723 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime1887419 : Nat.Prime 1887419 := by
  refine fastPratt 1887419 2 21 [2, 13, 229, 317] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime229 | exact ecPrime317

private theorem ecPrime26016183497 : Nat.Prime 26016183497 := by
  refine fastPratt 26016183497 3 35 [2, 2, 2, 1723, 1887419] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1723 | exact ecPrime1887419

private theorem ecPrime1248776807857 : Nat.Prime 1248776807857 := by
  refine fastPratt 1248776807857 7 41 [2, 2, 2, 2, 3, 26016183497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime26016183497

private theorem ecPrime66698250908829645767953630631681514861242923713841 : Nat.Prime 66698250908829645767953630631681514861242923713841 := by
  refine blsCheck 66698250908829645767953630631681514861242923713841 22633649220169683805804127156911131621820630042179 448562527522982342640 297051489762051046861 331488498 297051489762051046860 69 [2, 2, 2, 2, 3, 3, 3, 5, 166297, 1248776807857] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime166297 | exact ecPrime1248776807857

private theorem ecPrime24414104086403590442562214194083222019747927958251742320258212290928561 : Nat.Prime 24414104086403590442562214194083222019747927958251742320258212290928561 := by
  refine fastPratt 24414104086403590442562214194083222019747927958251742320258212290928561 3 234 [2, 2, 2, 2, 5, 61, 453823, 165279892709, 66698250908829645767953630631681514861242923713841] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime61 | exact ecPrime453823 | exact ecPrime165279892709 | exact ecPrime66698250908829645767953630631681514861242923713841

public theorem primeLeaf : Nat.Prime 24414104086403590442562214194083222019747927958251742320258212290928561 := ecPrime24414104086403590442562214194083222019747927958251742320258212290928561

end TailCertificate.DNew.P1308F2

public theorem TailCertificate.DNew.prime_24414104086403590442562214194083222019747927958251742320258212290928561 : Nat.Prime 24414104086403590442562214194083222019747927958251742320258212290928561 := TailCertificate.DNew.P1308F2.primeLeaf

#print axioms TailCertificate.DNew.prime_24414104086403590442562214194083222019747927958251742320258212290928561

