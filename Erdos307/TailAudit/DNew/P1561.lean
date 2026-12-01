module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1561F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime7333 : Nat.Prime 7333 := by norm_num

private theorem ecPrime92791 : Nat.Prime 92791 := by norm_num

private theorem ecPrime123118162758821 : Nat.Prime 123118162758821 := by
  refine fastPratt 123118162758821 3 47 [2, 2, 5, 83, 109, 7333, 92791] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime83 | exact ecPrime109 | exact ecPrime7333 | exact ecPrime92791

private theorem ecPrime1013508715830614473 : Nat.Prime 1013508715830614473 := by
  refine fastPratt 1013508715830614473 5 60 [2, 2, 2, 3, 7, 7, 7, 123118162758821] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime123118162758821

private theorem ecPrime24391100755179567907219 : Nat.Prime 24391100755179567907219 := by
  refine fastPratt 24391100755179567907219 2 75 [2, 3, 3, 7, 191, 1013508715830614473] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime191 | exact ecPrime1013508715830614473

private theorem ecPrime536604216613950493958819 : Nat.Prime 536604216613950493958819 := by
  refine fastPratt 536604216613950493958819 2 79 [2, 11, 24391100755179567907219] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime24391100755179567907219

private theorem ecPrime1073208433227900987917639 : Nat.Prime 1073208433227900987917639 := by
  refine fastPratt 1073208433227900987917639 11 80 [2, 536604216613950493958819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime536604216613950493958819

public theorem primeLeaf : Nat.Prime 1073208433227900987917639 := ecPrime1073208433227900987917639

end TailCertificate.DNew.P1561F0

public theorem TailCertificate.DNew.prime_1073208433227900987917639 : Nat.Prime 1073208433227900987917639 := TailCertificate.DNew.P1561F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1073208433227900987917639


namespace TailCertificate.DNew.P1561F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime563 : Nat.Prime 563 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime1327 : Nat.Prime 1327 := by norm_num

private theorem ecPrime1175723 : Nat.Prime 1175723 := by
  refine fastPratt 1175723 2 21 [2, 443, 1327] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime443 | exact ecPrime1327

private theorem ecPrime178709897 : Nat.Prime 178709897 := by
  refine fastPratt 178709897 3 28 [2, 2, 2, 19, 1175723] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime1175723

private theorem ecPrime1429679177 : Nat.Prime 1429679177 := by
  refine fastPratt 1429679177 3 31 [2, 2, 2, 178709897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime178709897

private theorem ecPrime128671125931 : Nat.Prime 128671125931 := by
  refine fastPratt 128671125931 2 37 [2, 3, 3, 5, 1429679177] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1429679177

private theorem ecPrime30543682105231030756591413008606357 : Nat.Prime 30543682105231030756591413008606357 := by
  refine blsCheck 30543682105231030756591413008606357 30062486497121805415060729749471496 2028371629176284 1625221293207327 7423 1625221293207326 51 [2, 2, 7, 563, 128671125931] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime563 | exact ecPrime128671125931

public theorem primeLeaf : Nat.Prime 30543682105231030756591413008606357 := ecPrime30543682105231030756591413008606357

end TailCertificate.DNew.P1561F1

public theorem TailCertificate.DNew.prime_30543682105231030756591413008606357 : Nat.Prime 30543682105231030756591413008606357 := TailCertificate.DNew.P1561F1.primeLeaf

#print axioms TailCertificate.DNew.prime_30543682105231030756591413008606357


namespace TailCertificate.DNew.P1561F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime35344609 : Nat.Prime 35344609 := by
  refine fastPratt 35344609 17 26 [2, 2, 2, 2, 2, 3, 13, 127, 223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime127 | exact ecPrime223

private theorem ecPrime1367 : Nat.Prime 1367 := by norm_num

private theorem ecPrime628687 : Nat.Prime 628687 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1429 : Nat.Prime 1429 := by norm_num

private theorem ecPrime2777977 : Nat.Prime 2777977 := by
  refine fastPratt 2777977 5 22 [2, 2, 2, 3, 3, 3, 3, 3, 1429] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1429

private theorem ecPrime27779771 : Nat.Prime 27779771 := by
  refine fastPratt 27779771 2 25 [2, 5, 2777977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime2777977

private theorem ecPrime28557604589 : Nat.Prime 28557604589 := by
  refine fastPratt 28557604589 2 35 [2, 2, 257, 27779771] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime257 | exact ecPrime27779771

private theorem ecPrime107722768537467859 : Nat.Prime 107722768537467859 := by
  refine fastPratt 107722768537467859 3 57 [2, 3, 628687, 28557604589] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime628687 | exact ecPrime28557604589

private theorem ecPrime1270933641113623993813862069447355793289 : Nat.Prime 1270933641113623993813862069447355793289 := by
  refine partialOrder 1270933641113623993813862069447355793289 608590784892452588965824682253384866682 1178056196725748506024 70 [2, 2, 2, 1367, 107722768537467859] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1367 | exact ecPrime107722768537467859

private theorem ecPrime359365220880858917074954988996381092781476232009 : Nat.Prime 359365220880858917074954988996381092781476232009 := by
  refine fastPratt 359365220880858917074954988996381092781476232009 3 158 [2, 2, 2, 35344609, 1270933641113623993813862069447355793289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime35344609 | exact ecPrime1270933641113623993813862069447355793289

public theorem primeLeaf : Nat.Prime 359365220880858917074954988996381092781476232009 := ecPrime359365220880858917074954988996381092781476232009

end TailCertificate.DNew.P1561F2

public theorem TailCertificate.DNew.prime_359365220880858917074954988996381092781476232009 : Nat.Prime 359365220880858917074954988996381092781476232009 := TailCertificate.DNew.P1561F2.primeLeaf

#print axioms TailCertificate.DNew.prime_359365220880858917074954988996381092781476232009

