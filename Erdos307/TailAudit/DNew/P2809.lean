module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2809F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1693 : Nat.Prime 1693 := by norm_num

private theorem ecPrime2029 : Nat.Prime 2029 := by norm_num

private theorem ecPrime82442329 : Nat.Prime 82442329 := by
  refine fastPratt 82442329 13 27 [2, 2, 2, 3, 1693, 2029] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1693 | exact ecPrime2029

private theorem ecPrime22589198147 : Nat.Prime 22589198147 := by
  refine fastPratt 22589198147 2 35 [2, 137, 82442329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime137 | exact ecPrime82442329

private theorem ecPrime28643103250397 : Nat.Prime 28643103250397 := by
  refine fastPratt 28643103250397 2 45 [2, 2, 317, 22589198147] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime317 | exact ecPrime22589198147

public theorem primeLeaf : Nat.Prime 28643103250397 := ecPrime28643103250397

end TailCertificate.DNew.P2809F0

public theorem TailCertificate.DNew.prime_28643103250397 : Nat.Prime 28643103250397 := TailCertificate.DNew.P2809F0.primeLeaf

#print axioms TailCertificate.DNew.prime_28643103250397


namespace TailCertificate.DNew.P2809F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime30661 : Nat.Prime 30661 := by norm_num

private theorem ecPrime905971229 : Nat.Prime 905971229 := by
  refine fastPratt 905971229 2 30 [2, 2, 83, 89, 30661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime89 | exact ecPrime30661

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime34673 : Nat.Prime 34673 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime77999 : Nat.Prime 77999 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime44959 : Nat.Prime 44959 := by norm_num

private theorem ecPrime2337869 : Nat.Prime 2337869 := by
  refine fastPratt 2337869 2 22 [2, 2, 13, 44959] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime44959

private theorem ecPrime126712499801 : Nat.Prime 126712499801 := by
  refine fastPratt 126712499801 3 37 [2, 2, 2, 5, 5, 271, 2337869] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime271 | exact ecPrime2337869

private theorem ecPrime21541124966171 : Nat.Prime 21541124966171 := by
  refine fastPratt 21541124966171 2 45 [2, 5, 17, 126712499801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime126712499801

private theorem ecPrime20162234474836461949 : Nat.Prime 20162234474836461949 := by
  refine fastPratt 20162234474836461949 6 65 [2, 2, 3, 77999, 21541124966171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime77999 | exact ecPrime21541124966171

private theorem ecPrime878050955868181834318042313 : Nat.Prime 878050955868181834318042313 := by
  refine fastPratt 878050955868181834318042313 3 90 [2, 2, 2, 157, 34673, 20162234474836461949] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime157 | exact ecPrime34673 | exact ecPrime20162234474836461949

private theorem ecPrime108186490891302918346832399280835324073 : Nat.Prime 108186490891302918346832399280835324073 := by
  refine fastPratt 108186490891302918346832399280835324073 3 127 [2, 2, 2, 17, 905971229, 878050955868181834318042313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime905971229 | exact ecPrime878050955868181834318042313

public theorem primeLeaf : Nat.Prime 108186490891302918346832399280835324073 := ecPrime108186490891302918346832399280835324073

end TailCertificate.DNew.P2809F1

public theorem TailCertificate.DNew.prime_108186490891302918346832399280835324073 : Nat.Prime 108186490891302918346832399280835324073 := TailCertificate.DNew.P2809F1.primeLeaf

#print axioms TailCertificate.DNew.prime_108186490891302918346832399280835324073


namespace TailCertificate.DNew.P2809F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime1153 : Nat.Prime 1153 := by norm_num

private theorem ecPrime19727831 : Nat.Prime 19727831 := by
  refine fastPratt 19727831 7 25 [2, 5, 29, 59, 1153] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime59 | exact ecPrime1153

private theorem ecPrime118366987 : Nat.Prime 118366987 := by
  refine fastPratt 118366987 2 27 [2, 3, 19727831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19727831

private theorem ecPrime669483678473 : Nat.Prime 669483678473 := by
  refine fastPratt 669483678473 3 40 [2, 2, 2, 7, 101, 118366987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime101 | exact ecPrime118366987

private theorem ecPrime2207 : Nat.Prime 2207 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime32479 : Nat.Prime 32479 := by norm_num

private theorem ecPrime49363 : Nat.Prime 49363 := by norm_num

private theorem ecPrime333478262417 : Nat.Prime 333478262417 := by
  refine fastPratt 333478262417 3 39 [2, 2, 2, 2, 13, 32479, 49363] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime32479 | exact ecPrime49363

private theorem ecPrime130056522342631 : Nat.Prime 130056522342631 := by
  refine fastPratt 130056522342631 12 47 [2, 3, 5, 13, 333478262417] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime333478262417

private theorem ecPrime37976504524048253 : Nat.Prime 37976504524048253 := by
  refine fastPratt 37976504524048253 2 56 [2, 2, 73, 130056522342631] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime130056522342631

private theorem ecPrime502884872907446966227 : Nat.Prime 502884872907446966227 := by
  refine fastPratt 502884872907446966227 2 69 [2, 3, 2207, 37976504524048253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2207 | exact ecPrime37976504524048253

private theorem ecPrime246679665750917603798048908815126163199344714059394055821 : Nat.Prime 246679665750917603798048908815126163199344714059394055821 := by
  refine partialOrder 246679665750917603798048908815126163199344714059394055821 7770162414525792448273652888087285613004532940599970918 20200392873750281605488969475882260 114 [2, 2, 3, 5, 669483678473, 502884872907446966227] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime669483678473 | exact ecPrime502884872907446966227

private theorem ecPrime177116000009158839526999116529260585177129504694644932079479 : Nat.Prime 177116000009158839526999116529260585177129504694644932079479 := by
  refine fastPratt 177116000009158839526999116529260585177129504694644932079479 13 197 [2, 359, 246679665750917603798048908815126163199344714059394055821] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime359 | exact ecPrime246679665750917603798048908815126163199344714059394055821

private theorem ecPrime205454560010624253851318975173942278805470225445788121212195641 : Nat.Prime 205454560010624253851318975173942278805470225445788121212195641 := by
  refine fastPratt 205454560010624253851318975173942278805470225445788121212195641 3 207 [2, 2, 2, 5, 29, 177116000009158839526999116529260585177129504694644932079479] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime177116000009158839526999116529260585177129504694644932079479

public theorem primeLeaf : Nat.Prime 205454560010624253851318975173942278805470225445788121212195641 := ecPrime205454560010624253851318975173942278805470225445788121212195641

end TailCertificate.DNew.P2809F2

public theorem TailCertificate.DNew.prime_205454560010624253851318975173942278805470225445788121212195641 : Nat.Prime 205454560010624253851318975173942278805470225445788121212195641 := TailCertificate.DNew.P2809F2.primeLeaf

#print axioms TailCertificate.DNew.prime_205454560010624253851318975173942278805470225445788121212195641

