module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1164F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime839 : Nat.Prime 839 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime1289 : Nat.Prime 1289 := by norm_num

private theorem ecPrime138812411 : Nat.Prime 138812411 := by
  refine fastPratt 138812411 2 28 [2, 5, 11, 11, 89, 1289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime89 | exact ecPrime1289

private theorem ecPrime2145580947934896382553 : Nat.Prime 2145580947934896382553 := by
  refine blsCheck 2145580947934896382553 1731393201131336564518 1110499288 928477097 1739 928477096 31 [2, 2, 2, 138812411] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime138812411

private theorem ecPrime50403987628886585818935077 : Nat.Prime 50403987628886585818935077 := by
  refine fastPratt 50403987628886585818935077 2 86 [2, 2, 7, 839, 2145580947934896382553] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime839 | exact ecPrime2145580947934896382553

public theorem primeLeaf : Nat.Prime 50403987628886585818935077 := ecPrime50403987628886585818935077

end TailCertificate.DNew.P1164F0

public theorem TailCertificate.DNew.prime_50403987628886585818935077 : Nat.Prime 50403987628886585818935077 := TailCertificate.DNew.P1164F0.primeLeaf

#print axioms TailCertificate.DNew.prime_50403987628886585818935077


namespace TailCertificate.DNew.P1164F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime599 : Nat.Prime 599 := by norm_num

private theorem ecPrime683 : Nat.Prime 683 := by norm_num

private theorem ecPrime16139 : Nat.Prime 16139 := by norm_num

private theorem ecPrime948029 : Nat.Prime 948029 := by norm_num

private theorem ecPrime7584233 : Nat.Prime 7584233 := by
  refine fastPratt 7584233 3 23 [2, 2, 2, 948029] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime948029

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime580303 : Nat.Prime 580303 := by norm_num

private theorem ecPrime1096772671 : Nat.Prime 1096772671 := by
  refine fastPratt 1096772671 3 31 [2, 3, 3, 3, 5, 7, 580303] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime580303

private theorem ecPrime14219586417774840274035793095565020402239342224485163549731409505726603393948253316601701 : Nat.Prime 14219586417774840274035793095565020402239342224485163549731409505726603393948253316601701 := by
  refine blsCheck 14219586417774840274035793095565020402239342224485163549731409505726603393948253316601701 2524457349385150247448758517454273252406768705027101534181292857641610978354620102586156 543735425787901374171030569100 259944585617361472829019643387 48096304256796217426817611026 259944585617361472829019643386 99 [2, 2, 3, 3, 5, 5, 11, 599, 683, 16139, 7584233, 1096772671] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime599 | exact ecPrime683 | exact ecPrime16139 | exact ecPrime7584233 | exact ecPrime1096772671

public theorem primeLeaf : Nat.Prime 14219586417774840274035793095565020402239342224485163549731409505726603393948253316601701 := ecPrime14219586417774840274035793095565020402239342224485163549731409505726603393948253316601701

end TailCertificate.DNew.P1164F1

public theorem TailCertificate.DNew.prime_14219586417774840274035793095565020402239342224485163549731409505726603393948253316601701 : Nat.Prime 14219586417774840274035793095565020402239342224485163549731409505726603393948253316601701 := TailCertificate.DNew.P1164F1.primeLeaf

#print axioms TailCertificate.DNew.prime_14219586417774840274035793095565020402239342224485163549731409505726603393948253316601701

