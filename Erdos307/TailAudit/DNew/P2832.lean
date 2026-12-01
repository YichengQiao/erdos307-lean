module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2832F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime774853 : Nat.Prime 774853 := by norm_num

private theorem ecPrime4649119 : Nat.Prime 4649119 := by
  refine fastPratt 4649119 3 23 [2, 3, 774853] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime774853

private theorem ecPrime171316353666953942808659237 : Nat.Prime 171316353666953942808659237 := by
  refine blsCheck 171316353666953942808659237 37851207772876483998786133 1097192084 380115317 142309368 380115316 31 [2, 2, 59, 4649119] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime4649119

public theorem primeLeaf : Nat.Prime 171316353666953942808659237 := ecPrime171316353666953942808659237

end TailCertificate.DNew.P2832F0

public theorem TailCertificate.DNew.prime_171316353666953942808659237 : Nat.Prime 171316353666953942808659237 := TailCertificate.DNew.P2832F0.primeLeaf

#print axioms TailCertificate.DNew.prime_171316353666953942808659237


namespace TailCertificate.DNew.P2832F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime757 : Nat.Prime 757 := by norm_num

private theorem ecPrime1733 : Nat.Prime 1733 := by norm_num

private theorem ecPrime271517 : Nat.Prime 271517 := by norm_num

private theorem ecPrime570413 : Nat.Prime 570413 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime733 : Nat.Prime 733 := by norm_num

private theorem ecPrime1543 : Nat.Prime 1543 := by norm_num

private theorem ecPrime4483 : Nat.Prime 4483 := by norm_num

private theorem ecPrime1845610376429 : Nat.Prime 1845610376429 := by
  refine fastPratt 1845610376429 2 41 [2, 2, 7, 13, 733, 1543, 4483] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime733 | exact ecPrime1543 | exact ecPrime4483

private theorem ecPrime180957309180304013343990242075874361278314716342584088463039862936665866905979823161 : Nat.Prime 180957309180304013343990242075874361278314716342584088463039862936665866905979823161 := by
  refine blsCheck 180957309180304013343990242075874361278314716342584088463039862936665866905979823161 61507881014255372135773769673559896606604563553851757619141944009987191534944967743 214689878024402474013519853644811080 154454538135712032182215729267760687 3926024371208 154454538135712032182215729267760686 118 [2, 2, 2, 3, 5, 13, 367, 757, 1733, 271517, 570413, 1845610376429] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime367 | exact ecPrime757 | exact ecPrime1733 | exact ecPrime271517 | exact ecPrime570413 | exact ecPrime1845610376429

public theorem primeLeaf : Nat.Prime 180957309180304013343990242075874361278314716342584088463039862936665866905979823161 := ecPrime180957309180304013343990242075874361278314716342584088463039862936665866905979823161

end TailCertificate.DNew.P2832F1

public theorem TailCertificate.DNew.prime_180957309180304013343990242075874361278314716342584088463039862936665866905979823161 : Nat.Prime 180957309180304013343990242075874361278314716342584088463039862936665866905979823161 := TailCertificate.DNew.P2832F1.primeLeaf

#print axioms TailCertificate.DNew.prime_180957309180304013343990242075874361278314716342584088463039862936665866905979823161

