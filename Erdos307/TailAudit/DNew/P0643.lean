module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0643F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime3301 : Nat.Prime 3301 := by norm_num

public theorem primeLeaf : Nat.Prime 3301 := ecPrime3301

end TailCertificate.DNew.P0643F0

public theorem TailCertificate.DNew.prime_3301 : Nat.Prime 3301 := TailCertificate.DNew.P0643F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3301


namespace TailCertificate.DNew.P0643F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime397351 : Nat.Prime 397351 := by norm_num

public theorem primeLeaf : Nat.Prime 397351 := ecPrime397351

end TailCertificate.DNew.P0643F1

public theorem TailCertificate.DNew.prime_397351 : Nat.Prime 397351 := TailCertificate.DNew.P0643F1.primeLeaf

#print axioms TailCertificate.DNew.prime_397351


namespace TailCertificate.DNew.P0643F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime1087 : Nat.Prime 1087 := by norm_num

private theorem ecPrime62603 : Nat.Prime 62603 := by norm_num

private theorem ecPrime46137534559 : Nat.Prime 46137534559 := by
  refine fastPratt 46137534559 6 36 [2, 3, 113, 1087, 62603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime113 | exact ecPrime1087 | exact ecPrime62603

public theorem primeLeaf : Nat.Prime 46137534559 := ecPrime46137534559

end TailCertificate.DNew.P0643F2

public theorem TailCertificate.DNew.prime_46137534559 : Nat.Prime 46137534559 := TailCertificate.DNew.P0643F2.primeLeaf

#print axioms TailCertificate.DNew.prime_46137534559


namespace TailCertificate.DNew.P0643F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime4073 : Nat.Prime 4073 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime337 : Nat.Prime 337 := by norm_num

private theorem ecPrime110573 : Nat.Prime 110573 := by norm_num

private theorem ecPrime22114601 : Nat.Prime 22114601 := by
  refine fastPratt 22114601 3 25 [2, 2, 2, 5, 5, 110573] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime110573

private theorem ecPrime193171924319041 : Nat.Prime 193171924319041 := by
  refine fastPratt 193171924319041 7 48 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 337, 22114601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime337 | exact ecPrime22114601

private theorem ecPrime1573578495502907987 : Nat.Prime 1573578495502907987 := by
  refine fastPratt 1573578495502907987 2 61 [2, 4073, 193171924319041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4073 | exact ecPrime193171924319041

public theorem primeLeaf : Nat.Prime 1573578495502907987 := ecPrime1573578495502907987

end TailCertificate.DNew.P0643F3

public theorem TailCertificate.DNew.prime_1573578495502907987 : Nat.Prime 1573578495502907987 := TailCertificate.DNew.P0643F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1573578495502907987


namespace TailCertificate.DNew.P0643F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime3989 : Nat.Prime 3989 := by norm_num

private theorem ecPrime1171 : Nat.Prime 1171 := by norm_num

private theorem ecPrime37549 : Nat.Prime 37549 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime263561 : Nat.Prime 263561 := by norm_num

private theorem ecPrime1641985031 : Nat.Prime 1641985031 := by
  refine fastPratt 1641985031 13 31 [2, 5, 7, 89, 263561] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime89 | exact ecPrime263561

private theorem ecPrime50682913959282636799 : Nat.Prime 50682913959282636799 := by
  refine fastPratt 50682913959282636799 3 66 [2, 3, 3, 3, 13, 1171, 37549, 1641985031] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1171 | exact ecPrime37549 | exact ecPrime1641985031

private theorem ecPrime78297242229723631287764597126641 : Nat.Prime 78297242229723631287764597126641 := by
  refine fastPratt 78297242229723631287764597126641 21 106 [2, 2, 2, 2, 3, 5, 13, 19, 47, 139, 3989, 50682913959282636799] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime19 | exact ecPrime47 | exact ecPrime139 | exact ecPrime3989 | exact ecPrime50682913959282636799

public theorem primeLeaf : Nat.Prime 78297242229723631287764597126641 := ecPrime78297242229723631287764597126641

end TailCertificate.DNew.P0643F4

public theorem TailCertificate.DNew.prime_78297242229723631287764597126641 : Nat.Prime 78297242229723631287764597126641 := TailCertificate.DNew.P0643F4.primeLeaf

#print axioms TailCertificate.DNew.prime_78297242229723631287764597126641


namespace TailCertificate.DNew.P0643F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime12163 : Nat.Prime 12163 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime6643837 : Nat.Prime 6643837 := by
  refine fastPratt 6643837 2 23 [2, 2, 3, 3, 3, 227, 271] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime227 | exact ecPrime271

private theorem ecPrime1777797767483 : Nat.Prime 1777797767483 := by
  refine fastPratt 1777797767483 5 41 [2, 11, 12163, 6643837] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime12163 | exact ecPrime6643837

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime14639 : Nat.Prime 14639 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime1019 : Nat.Prime 1019 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime1979 : Nat.Prime 1979 := by norm_num

private theorem ecPrime1345502311 : Nat.Prime 1345502311 := by
  refine fastPratt 1345502311 29 31 [2, 3, 5, 131, 173, 1979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime131 | exact ecPrime173 | exact ecPrime1979

private theorem ecPrime87479549610613837 : Nat.Prime 87479549610613837 := by
  refine fastPratt 87479549610613837 2 57 [2, 2, 3, 13, 409, 1019, 1345502311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime409 | exact ecPrime1019 | exact ecPrime1345502311

private theorem ecPrime30734715041994623036233 : Nat.Prime 30734715041994623036233 := by
  refine fastPratt 30734715041994623036233 15 75 [2, 2, 2, 3, 14639, 87479549610613837] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime14639 | exact ecPrime87479549610613837

private theorem ecPrime217970599077825866572964437 : Nat.Prime 217970599077825866572964437 := by
  refine fastPratt 217970599077825866572964437 2 88 [2, 2, 3, 3, 197, 30734715041994623036233] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime197 | exact ecPrime30734715041994623036233

private theorem ecPrime2325045866504945304977076073342524012427 : Nat.Prime 2325045866504945304977076073342524012427 := by
  refine fastPratt 2325045866504945304977076073342524012427 3 131 [2, 3, 1777797767483, 217970599077825866572964437] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1777797767483 | exact ecPrime217970599077825866572964437

public theorem primeLeaf : Nat.Prime 2325045866504945304977076073342524012427 := ecPrime2325045866504945304977076073342524012427

end TailCertificate.DNew.P0643F5

public theorem TailCertificate.DNew.prime_2325045866504945304977076073342524012427 : Nat.Prime 2325045866504945304977076073342524012427 := TailCertificate.DNew.P0643F5.primeLeaf

#print axioms TailCertificate.DNew.prime_2325045866504945304977076073342524012427

