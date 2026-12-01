module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2644F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime34589 : Nat.Prime 34589 := by norm_num

private theorem ecPrime915709187 : Nat.Prime 915709187 := by
  refine fastPratt 915709187 2 30 [2, 7, 31, 61, 34589] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime31 | exact ecPrime61 | exact ecPrime34589

public theorem primeLeaf : Nat.Prime 915709187 := ecPrime915709187

end TailCertificate.DNew.P2644F0

public theorem TailCertificate.DNew.prime_915709187 : Nat.Prime 915709187 := TailCertificate.DNew.P2644F0.primeLeaf

#print axioms TailCertificate.DNew.prime_915709187


namespace TailCertificate.DNew.P2644F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime26489 : Nat.Prime 26489 := by norm_num

private theorem ecPrime1438034833 : Nat.Prime 1438034833 := by
  refine fastPratt 1438034833 5 31 [2, 2, 2, 2, 3, 3, 13, 29, 26489] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime29 | exact ecPrime26489

public theorem primeLeaf : Nat.Prime 1438034833 := ecPrime1438034833

end TailCertificate.DNew.P2644F1

public theorem TailCertificate.DNew.prime_1438034833 : Nat.Prime 1438034833 := TailCertificate.DNew.P2644F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1438034833


namespace TailCertificate.DNew.P2644F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime2887 : Nat.Prime 2887 := by norm_num

private theorem ecPrime79423 : Nat.Prime 79423 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime739 : Nat.Prime 739 := by norm_num

private theorem ecPrime1109 : Nat.Prime 1109 := by norm_num

private theorem ecPrime1430936047 : Nat.Prime 1430936047 := by
  refine fastPratt 1430936047 3 31 [2, 3, 3, 97, 739, 1109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime739 | exact ecPrime1109

private theorem ecPrime37945159950601268573144507 : Nat.Prime 37945159950601268573144507 := by
  refine partialOrder 37945159950601268573144507 1420650572581197187435858 227298467321762 48 [2, 79423, 1430936047] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime79423 | exact ecPrime1430936047

private theorem ecPrime219095353554771724741336383419 : Nat.Prime 219095353554771724741336383419 := by
  refine fastPratt 219095353554771724741336383419 2 98 [2, 2887, 37945159950601268573144507] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2887 | exact ecPrime37945159950601268573144507

private theorem ecPrime438190707109543449482672766839 : Nat.Prime 438190707109543449482672766839 := by
  refine fastPratt 438190707109543449482672766839 7 99 [2, 219095353554771724741336383419] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime219095353554771724741336383419

public theorem primeLeaf : Nat.Prime 438190707109543449482672766839 := ecPrime438190707109543449482672766839

end TailCertificate.DNew.P2644F2

public theorem TailCertificate.DNew.prime_438190707109543449482672766839 : Nat.Prime 438190707109543449482672766839 := TailCertificate.DNew.P2644F2.primeLeaf

#print axioms TailCertificate.DNew.prime_438190707109543449482672766839


namespace TailCertificate.DNew.P2644F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime14243 : Nat.Prime 14243 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime38671 : Nat.Prime 38671 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1087 : Nat.Prime 1087 := by norm_num

private theorem ecPrime366973 : Nat.Prime 366973 := by norm_num

private theorem ecPrime4403677 : Nat.Prime 4403677 := by
  refine fastPratt 4403677 5 23 [2, 2, 3, 366973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime366973

private theorem ecPrime861623441821 : Nat.Prime 861623441821 := by
  refine fastPratt 861623441821 6 40 [2, 2, 3, 3, 5, 1087, 4403677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1087 | exact ecPrime4403677

private theorem ecPrime236996953216813723731526021503691897159653903741822595483 : Nat.Prime 236996953216813723731526021503691897159653903741822595483 := by
  refine blsCheck 236996953216813723731526021503691897159653903741822595483 111474516876601885331914506684933520651034531412871805092 241231710717963608972862 53226111039152393896235 4072620748 53226111039152393896234 78 [2, 3, 13, 101, 919, 38671, 861623441821] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime101 | exact ecPrime919 | exact ecPrime38671 | exact ecPrime861623441821

private theorem ecPrime128270808977348958950108754722529180267308120937801610643646023 : Nat.Prime 128270808977348958950108754722529180267308120937801610643646023 := by
  refine fastPratt 128270808977348958950108754722529180267308120937801610643646023 5 207 [2, 19, 14243, 236996953216813723731526021503691897159653903741822595483] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime14243 | exact ecPrime236996953216813723731526021503691897159653903741822595483

public theorem primeLeaf : Nat.Prime 128270808977348958950108754722529180267308120937801610643646023 := ecPrime128270808977348958950108754722529180267308120937801610643646023

end TailCertificate.DNew.P2644F3

public theorem TailCertificate.DNew.prime_128270808977348958950108754722529180267308120937801610643646023 : Nat.Prime 128270808977348958950108754722529180267308120937801610643646023 := TailCertificate.DNew.P2644F3.primeLeaf

#print axioms TailCertificate.DNew.prime_128270808977348958950108754722529180267308120937801610643646023

