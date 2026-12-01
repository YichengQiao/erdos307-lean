module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2678F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime146953 : Nat.Prime 146953 := by norm_num

public theorem primeLeaf : Nat.Prime 146953 := ecPrime146953

end TailCertificate.DNew.P2678F0

public theorem TailCertificate.DNew.prime_146953 : Nat.Prime 146953 := TailCertificate.DNew.P2678F0.primeLeaf

#print axioms TailCertificate.DNew.prime_146953


namespace TailCertificate.DNew.P2678F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime65447 : Nat.Prime 65447 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime5659 : Nat.Prime 5659 := by norm_num

private theorem ecPrime1018621 : Nat.Prime 1018621 := by
  refine fastPratt 1018621 2 20 [2, 2, 3, 3, 5, 5659] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime5659

private theorem ecPrime1880374367 : Nat.Prime 1880374367 := by
  refine fastPratt 1880374367 5 31 [2, 13, 71, 1018621] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime71 | exact ecPrime1018621

private theorem ecPrime57848814694321587104186671223 : Nat.Prime 57848814694321587104186671223 := by
  refine partialOrder 57848814694321587104186671223 40442661514937958801289553623 246129722394098 48 [2, 65447, 1880374367] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime65447 | exact ecPrime1880374367

public theorem primeLeaf : Nat.Prime 57848814694321587104186671223 := ecPrime57848814694321587104186671223

end TailCertificate.DNew.P2678F1

public theorem TailCertificate.DNew.prime_57848814694321587104186671223 : Nat.Prime 57848814694321587104186671223 := TailCertificate.DNew.P2678F1.primeLeaf

#print axioms TailCertificate.DNew.prime_57848814694321587104186671223


namespace TailCertificate.DNew.P2678F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime556841 : Nat.Prime 556841 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime3911 : Nat.Prime 3911 := by norm_num

private theorem ecPrime3058403 : Nat.Prime 3058403 := by
  refine fastPratt 3058403 2 22 [2, 17, 23, 3911] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime23 | exact ecPrime3911

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime18131 : Nat.Prime 18131 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime613 : Nat.Prime 613 := by norm_num

private theorem ecPrime3058871 : Nat.Prime 3058871 := by
  refine fastPratt 3058871 14 22 [2, 5, 499, 613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime499 | exact ecPrime613

private theorem ecPrime6117743 : Nat.Prime 6117743 := by
  refine fastPratt 6117743 5 23 [2, 3058871] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3058871

private theorem ecPrime23737050843263 : Nat.Prime 23737050843263 := by
  refine fastPratt 23737050843263 5 45 [2, 107, 18131, 6117743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime107 | exact ecPrime18131 | exact ecPrime6117743

private theorem ecPrime47474101686527 : Nat.Prime 47474101686527 := by
  refine fastPratt 47474101686527 5 46 [2, 23737050843263] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23737050843263

private theorem ecPrime531022068950022561947262261381433432615831645609016904209649629751885018323 : Nat.Prime 531022068950022561947262261381433432615831645609016904209649629751885018323 := by
  refine blsCheck 531022068950022561947262261381433432615831645609016904209649629751885018323 125282932325387769865138533191709199673476881304629729684179322530976387283 22476437001647872433645813038 9895082631767218636300519797 1051132915134812419 9895082631767218636300519796 95 [2, 139, 556841, 3058403, 47474101686527] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime139 | exact ecPrime556841 | exact ecPrime3058403 | exact ecPrime47474101686527

public theorem primeLeaf : Nat.Prime 531022068950022561947262261381433432615831645609016904209649629751885018323 := ecPrime531022068950022561947262261381433432615831645609016904209649629751885018323

end TailCertificate.DNew.P2678F2

public theorem TailCertificate.DNew.prime_531022068950022561947262261381433432615831645609016904209649629751885018323 : Nat.Prime 531022068950022561947262261381433432615831645609016904209649629751885018323 := TailCertificate.DNew.P2678F2.primeLeaf

#print axioms TailCertificate.DNew.prime_531022068950022561947262261381433432615831645609016904209649629751885018323

