module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3101F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime333227 : Nat.Prime 333227 := by norm_num

private theorem ecPrime1999363 : Nat.Prime 1999363 := by
  refine fastPratt 1999363 7 21 [2, 3, 333227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime333227

private theorem ecPrime1331575759 : Nat.Prime 1331575759 := by
  refine fastPratt 1331575759 13 31 [2, 3, 3, 37, 1999363] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime1999363

private theorem ecPrime1786974668579 : Nat.Prime 1786974668579 := by
  refine fastPratt 1786974668579 2 41 [2, 11, 61, 1331575759] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime61 | exact ecPrime1331575759

public theorem primeLeaf : Nat.Prime 1786974668579 := ecPrime1786974668579

end TailCertificate.DNew.P3101F0

public theorem TailCertificate.DNew.prime_1786974668579 : Nat.Prime 1786974668579 := TailCertificate.DNew.P3101F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1786974668579


namespace TailCertificate.DNew.P3101F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5701 : Nat.Prime 5701 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime69497 : Nat.Prime 69497 := by norm_num

private theorem ecPrime110603 : Nat.Prime 110603 := by norm_num

private theorem ecPrime76865766911 : Nat.Prime 76865766911 := by
  refine fastPratt 76865766911 13 37 [2, 5, 69497, 110603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime69497 | exact ecPrime110603

private theorem ecPrime876423474319223 : Nat.Prime 876423474319223 := by
  refine fastPratt 876423474319223 5 50 [2, 5701, 76865766911] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5701 | exact ecPrime76865766911

public theorem primeLeaf : Nat.Prime 876423474319223 := ecPrime876423474319223

end TailCertificate.DNew.P3101F1

public theorem TailCertificate.DNew.prime_876423474319223 : Nat.Prime 876423474319223 := TailCertificate.DNew.P3101F1.primeLeaf

#print axioms TailCertificate.DNew.prime_876423474319223


namespace TailCertificate.DNew.P3101F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13477 : Nat.Prime 13477 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime86979311 : Nat.Prime 86979311 := by
  refine fastPratt 86979311 11 27 [2, 5, 11, 17, 193, 241] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime17 | exact ecPrime193 | exact ecPrime241

private theorem ecPrime528498470739541 : Nat.Prime 528498470739541 := by
  refine fastPratt 528498470739541 14 49 [2, 2, 3, 5, 7, 17, 23, 37, 86979311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime17 | exact ecPrime23 | exact ecPrime37 | exact ecPrime86979311

private theorem ecPrime9512972473311739 : Nat.Prime 9512972473311739 := by
  refine fastPratt 9512972473311739 2 54 [2, 3, 3, 528498470739541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime528498470739541

private theorem ecPrime114155669679740869 : Nat.Prime 114155669679740869 := by
  refine fastPratt 114155669679740869 6 57 [2, 2, 3, 9512972473311739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime9512972473311739

private theorem ecPrime55385134569859236894469 : Nat.Prime 55385134569859236894469 := by
  refine fastPratt 55385134569859236894469 2 76 [2, 2, 3, 3, 13477, 114155669679740869] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13477 | exact ecPrime114155669679740869

public theorem primeLeaf : Nat.Prime 55385134569859236894469 := ecPrime55385134569859236894469

end TailCertificate.DNew.P3101F2

public theorem TailCertificate.DNew.prime_55385134569859236894469 : Nat.Prime 55385134569859236894469 := TailCertificate.DNew.P3101F2.primeLeaf

#print axioms TailCertificate.DNew.prime_55385134569859236894469


namespace TailCertificate.DNew.P3101F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime577 : Nat.Prime 577 := by norm_num

private theorem ecPrime983 : Nat.Prime 983 := by norm_num

private theorem ecPrime2357 : Nat.Prime 2357 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime701 : Nat.Prime 701 := by norm_num

private theorem ecPrime4904197 : Nat.Prime 4904197 := by
  refine fastPratt 4904197 2 23 [2, 2, 3, 11, 53, 701] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime53 | exact ecPrime701

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime769 : Nat.Prime 769 := by norm_num

private theorem ecPrime1181 : Nat.Prime 1181 := by norm_num

private theorem ecPrime99900791 : Nat.Prime 99900791 := by
  refine fastPratt 99900791 11 27 [2, 5, 11, 769, 1181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime769 | exact ecPrime1181

private theorem ecPrime1798214239 : Nat.Prime 1798214239 := by
  refine fastPratt 1798214239 3 31 [2, 3, 3, 99900791] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime99900791

private theorem ecPrime1030393106447777183681894052224344756000937964674789476821319 : Nat.Prime 1030393106447777183681894052224344756000937964674789476821319 := by
  refine blsCheck 1030393106447777183681894052224344756000937964674789476821319 510843829201463658242457593473603481422574893267707380438277 70737466861711761779697126 13560544913231387915675129 205922564 13560544913231387915675128 86 [2, 3, 577, 983, 2357, 4904197, 1798214239] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime577 | exact ecPrime983 | exact ecPrime2357 | exact ecPrime4904197 | exact ecPrime1798214239

public theorem primeLeaf : Nat.Prime 1030393106447777183681894052224344756000937964674789476821319 := ecPrime1030393106447777183681894052224344756000937964674789476821319

end TailCertificate.DNew.P3101F3

public theorem TailCertificate.DNew.prime_1030393106447777183681894052224344756000937964674789476821319 : Nat.Prime 1030393106447777183681894052224344756000937964674789476821319 := TailCertificate.DNew.P3101F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1030393106447777183681894052224344756000937964674789476821319

