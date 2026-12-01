module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2078F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime4549 : Nat.Prime 4549 := by norm_num

public theorem primeLeaf : Nat.Prime 4549 := ecPrime4549

end TailCertificate.DNew.P2078F0

public theorem TailCertificate.DNew.prime_4549 : Nat.Prime 4549 := TailCertificate.DNew.P2078F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4549


namespace TailCertificate.DNew.P2078F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5023 : Nat.Prime 5023 := by norm_num

private theorem ecPrime571 : Nat.Prime 571 := by norm_num

private theorem ecPrime62099 : Nat.Prime 62099 := by norm_num

private theorem ecPrime70917059 : Nat.Prime 70917059 := by
  refine fastPratt 70917059 2 27 [2, 571, 62099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime571 | exact ecPrime62099

private theorem ecPrime10237681012918763955647319401657 : Nat.Prime 10237681012918763955647319401657 := by
  refine blsCheck 10237681012918763955647319401657 6194677441401020707457431203268 2849731098856 2773581290219 1260647 2773581290218 42 [2, 2, 2, 5023, 70917059] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5023 | exact ecPrime70917059

private theorem ecPrime9725796962272825757864953431574151 : Nat.Prime 9725796962272825757864953431574151 := by
  refine fastPratt 9725796962272825757864953431574151 7 113 [2, 5, 5, 19, 10237681012918763955647319401657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime10237681012918763955647319401657

public theorem primeLeaf : Nat.Prime 9725796962272825757864953431574151 := ecPrime9725796962272825757864953431574151

end TailCertificate.DNew.P2078F1

public theorem TailCertificate.DNew.prime_9725796962272825757864953431574151 : Nat.Prime 9725796962272825757864953431574151 := TailCertificate.DNew.P2078F1.primeLeaf

#print axioms TailCertificate.DNew.prime_9725796962272825757864953431574151


namespace TailCertificate.DNew.P2078F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1361 : Nat.Prime 1361 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime6329 : Nat.Prime 6329 := by norm_num

private theorem ecPrime8316307 : Nat.Prime 8316307 := by
  refine fastPratt 8316307 2 23 [2, 3, 3, 73, 6329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime6329

private theorem ecPrime28890850519 : Nat.Prime 28890850519 := by
  refine fastPratt 28890850519 3 35 [2, 3, 3, 193, 8316307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime193 | exact ecPrime8316307

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime661 : Nat.Prime 661 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime168409 : Nat.Prime 168409 := by norm_num

private theorem ecPrime1684091 : Nat.Prime 1684091 := by
  refine fastPratt 1684091 6 21 [2, 5, 168409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime168409

private theorem ecPrime2446778763899 : Nat.Prime 2446778763899 := by
  refine fastPratt 2446778763899 2 42 [2, 7, 157, 661, 1684091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime157 | exact ecPrime661 | exact ecPrime1684091

private theorem ecPrime1487342643303903906833225910868800582326340949831301369634481138345505027 : Nat.Prime 1487342643303903906833225910868800582326340949831301369634481138345505027 := by
  refine blsCheck 1487342643303903906833225910868800582326340949831301369634481138345505027 712478267159149008513001485022695729675523622647014497248694623553281640 3655920570580334107969182158 376309347995799020928466585 111280104939913289 376309347995799020928466584 92 [2, 19, 1361, 28890850519, 2446778763899] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime1361 | exact ecPrime28890850519 | exact ecPrime2446778763899

public theorem primeLeaf : Nat.Prime 1487342643303903906833225910868800582326340949831301369634481138345505027 := ecPrime1487342643303903906833225910868800582326340949831301369634481138345505027

end TailCertificate.DNew.P2078F2

public theorem TailCertificate.DNew.prime_1487342643303903906833225910868800582326340949831301369634481138345505027 : Nat.Prime 1487342643303903906833225910868800582326340949831301369634481138345505027 := TailCertificate.DNew.P2078F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1487342643303903906833225910868800582326340949831301369634481138345505027

