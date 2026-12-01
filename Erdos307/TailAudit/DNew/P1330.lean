module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1330F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime395089 : Nat.Prime 395089 := by norm_num

public theorem primeLeaf : Nat.Prime 395089 := ecPrime395089

end TailCertificate.DNew.P1330F0

public theorem TailCertificate.DNew.prime_395089 : Nat.Prime 395089 := TailCertificate.DNew.P1330F0.primeLeaf

#print axioms TailCertificate.DNew.prime_395089


namespace TailCertificate.DNew.P1330F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime83389 : Nat.Prime 83389 := by norm_num

private theorem ecPrime4503007 : Nat.Prime 4503007 := by
  refine fastPratt 4503007 3 23 [2, 3, 3, 3, 83389] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime83389

public theorem primeLeaf : Nat.Prime 4503007 := ecPrime4503007

end TailCertificate.DNew.P1330F1

public theorem TailCertificate.DNew.prime_4503007 : Nat.Prime 4503007 := TailCertificate.DNew.P1330F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4503007


namespace TailCertificate.DNew.P1330F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime3697 : Nat.Prime 3697 := by norm_num

private theorem ecPrime13368353 : Nat.Prime 13368353 := by
  refine fastPratt 13368353 3 24 [2, 2, 2, 2, 2, 113, 3697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime113 | exact ecPrime3697

private theorem ecPrime30880895431 : Nat.Prime 30880895431 := by
  refine fastPratt 30880895431 7 35 [2, 3, 5, 7, 11, 13368353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime13368353

private theorem ecPrime5090283279264317 : Nat.Prime 5090283279264317 := by
  refine fastPratt 5090283279264317 2 53 [2, 2, 7, 7, 29, 29, 30880895431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime29 | exact ecPrime30880895431

public theorem primeLeaf : Nat.Prime 5090283279264317 := ecPrime5090283279264317

end TailCertificate.DNew.P1330F2

public theorem TailCertificate.DNew.prime_5090283279264317 : Nat.Prime 5090283279264317 := TailCertificate.DNew.P1330F2.primeLeaf

#print axioms TailCertificate.DNew.prime_5090283279264317


namespace TailCertificate.DNew.P1330F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime1025137 : Nat.Prime 1025137 := by
  refine fastPratt 1025137 5 20 [2, 2, 2, 2, 3, 3, 3, 3, 7, 113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime113

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime195146173 : Nat.Prime 195146173 := by
  refine fastPratt 195146173 6 28 [2, 2, 3, 3, 3, 3, 13, 107, 433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime107 | exact ecPrime433

private theorem ecPrime189648881108464549 : Nat.Prime 189648881108464549 := by
  refine fastPratt 189648881108464549 2 58 [2, 2, 3, 79, 1025137, 195146173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime79 | exact ecPrime1025137 | exact ecPrime195146173

private theorem ecPrime29205927690703540547 : Nat.Prime 29205927690703540547 := by
  refine fastPratt 29205927690703540547 5 65 [2, 7, 11, 189648881108464549] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime189648881108464549

public theorem primeLeaf : Nat.Prime 29205927690703540547 := ecPrime29205927690703540547

end TailCertificate.DNew.P1330F3

public theorem TailCertificate.DNew.prime_29205927690703540547 : Nat.Prime 29205927690703540547 := TailCertificate.DNew.P1330F3.primeLeaf

#print axioms TailCertificate.DNew.prime_29205927690703540547


namespace TailCertificate.DNew.P1330F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime434813 : Nat.Prime 434813 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime1283 : Nat.Prime 1283 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime7759 : Nat.Prime 7759 := by norm_num

private theorem ecPrime53956087 : Nat.Prime 53956087 := by
  refine fastPratt 53956087 3 26 [2, 3, 19, 61, 7759] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime61 | exact ecPrime7759

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime138829 : Nat.Prime 138829 := by norm_num

private theorem ecPrime206597 : Nat.Prime 206597 := by norm_num

private theorem ecPrime1204629506347 : Nat.Prime 1204629506347 := by
  refine fastPratt 1204629506347 2 41 [2, 3, 7, 138829, 206597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime138829 | exact ecPrime206597

private theorem ecPrime21500227429281257 : Nat.Prime 21500227429281257 := by
  refine fastPratt 21500227429281257 3 55 [2, 2, 2, 23, 97, 1204629506347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime97 | exact ecPrime1204629506347

private theorem ecPrime84527728239975970938757530294994724032883365117517070071357 : Nat.Prime 84527728239975970938757530294994724032883365117517070071357 := by
  refine partialOrder 84527728239975970938757530294994724032883365117517070071357 60671449372434491314388032910502696827585632946528845024194 1113298834493547085026253650556 100 [2, 2, 11, 17, 1283, 53956087, 21500227429281257] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime17 | exact ecPrime1283 | exact ecPrime53956087 | exact ecPrime21500227429281257

private theorem ecPrime2572762856944607029625578461411027865863708024579006485225586586871 : Nat.Prime 2572762856944607029625578461411027865863708024579006485225586586871 := by
  refine fastPratt 2572762856944607029625578461411027865863708024579006485225586586871 13 221 [2, 5, 7, 434813, 84527728239975970938757530294994724032883365117517070071357] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime434813 | exact ecPrime84527728239975970938757530294994724032883365117517070071357

public theorem primeLeaf : Nat.Prime 2572762856944607029625578461411027865863708024579006485225586586871 := ecPrime2572762856944607029625578461411027865863708024579006485225586586871

end TailCertificate.DNew.P1330F4

public theorem TailCertificate.DNew.prime_2572762856944607029625578461411027865863708024579006485225586586871 : Nat.Prime 2572762856944607029625578461411027865863708024579006485225586586871 := TailCertificate.DNew.P1330F4.primeLeaf

#print axioms TailCertificate.DNew.prime_2572762856944607029625578461411027865863708024579006485225586586871

