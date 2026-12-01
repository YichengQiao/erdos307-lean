module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0360F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime587 : Nat.Prime 587 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime8471803 : Nat.Prime 8471803 := by
  refine fastPratt 8471803 3 24 [2, 3, 61, 79, 293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime79 | exact ecPrime293

private theorem ecPrime606699700043 : Nat.Prime 606699700043 := by
  refine fastPratt 606699700043 2 40 [2, 61, 587, 8471803] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime587 | exact ecPrime8471803

private theorem ecPrime474439165433627 : Nat.Prime 474439165433627 := by
  refine fastPratt 474439165433627 5 49 [2, 17, 23, 606699700043] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime23 | exact ecPrime606699700043

public theorem primeLeaf : Nat.Prime 474439165433627 := ecPrime474439165433627

end TailCertificate.DNew.P0360F0

public theorem TailCertificate.DNew.prime_474439165433627 : Nat.Prime 474439165433627 := TailCertificate.DNew.P0360F0.primeLeaf

#print axioms TailCertificate.DNew.prime_474439165433627


namespace TailCertificate.DNew.P0360F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime10333 : Nat.Prime 10333 := by norm_num

private theorem ecPrime1405289 : Nat.Prime 1405289 := by
  refine fastPratt 1405289 3 21 [2, 2, 2, 17, 10333] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime10333

private theorem ecPrime238899131 : Nat.Prime 238899131 := by
  refine fastPratt 238899131 2 28 [2, 5, 17, 1405289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime1405289

private theorem ecPrime81411383558971458691805972779 : Nat.Prime 81411383558971458691805972779 := by
  refine blsCheck 81411383558971458691805972779 62335665112775290633190934078 15767342646 12467142949 327467439 12467142948 34 [2, 3, 11, 238899131] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime238899131

public theorem primeLeaf : Nat.Prime 81411383558971458691805972779 := ecPrime81411383558971458691805972779

end TailCertificate.DNew.P0360F1

public theorem TailCertificate.DNew.prime_81411383558971458691805972779 : Nat.Prime 81411383558971458691805972779 := TailCertificate.DNew.P0360F1.primeLeaf

#print axioms TailCertificate.DNew.prime_81411383558971458691805972779


namespace TailCertificate.DNew.P0360F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime272449 : Nat.Prime 272449 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime2843 : Nat.Prime 2843 := by norm_num

private theorem ecPrime2558701 : Nat.Prime 2558701 := by
  refine fastPratt 2558701 2 22 [2, 2, 3, 3, 5, 5, 2843] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime2843

private theorem ecPrime1234307059234512603455576187403 : Nat.Prime 1234307059234512603455576187403 := by
  refine partialOrder 1234307059234512603455576187403 197146904834454341177434195444 25393130250211074 55 [2, 3, 13, 467, 272449, 2558701] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime467 | exact ecPrime272449 | exact ecPrime2558701

public theorem primeLeaf : Nat.Prime 1234307059234512603455576187403 := ecPrime1234307059234512603455576187403

end TailCertificate.DNew.P0360F2

public theorem TailCertificate.DNew.prime_1234307059234512603455576187403 : Nat.Prime 1234307059234512603455576187403 := TailCertificate.DNew.P0360F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1234307059234512603455576187403


namespace TailCertificate.DNew.P0360F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1181 : Nat.Prime 1181 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime14831 : Nat.Prime 14831 := by norm_num

private theorem ecPrime12398717 : Nat.Prime 12398717 := by
  refine fastPratt 12398717 2 24 [2, 2, 11, 19, 14831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime14831

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime733 : Nat.Prime 733 := by norm_num

private theorem ecPrime523256449 : Nat.Prime 523256449 := by
  refine fastPratt 523256449 19 29 [2, 2, 2, 2, 2, 2, 2, 3, 11, 13, 13, 733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime733

private theorem ecPrime12937363300208870013806530279740131579 : Nat.Prime 12937363300208870013806530279740131579 := by
  refine partialOrder 12937363300208870013806530279740131579 4988101185003312925485331666482526302 15323967783058353746 64 [2, 1181, 12398717, 523256449] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1181 | exact ecPrime12398717 | exact ecPrime523256449

public theorem primeLeaf : Nat.Prime 12937363300208870013806530279740131579 := ecPrime12937363300208870013806530279740131579

end TailCertificate.DNew.P0360F3

public theorem TailCertificate.DNew.prime_12937363300208870013806530279740131579 : Nat.Prime 12937363300208870013806530279740131579 := TailCertificate.DNew.P0360F3.primeLeaf

#print axioms TailCertificate.DNew.prime_12937363300208870013806530279740131579

