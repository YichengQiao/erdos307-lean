module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3098F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime5779 : Nat.Prime 5779 := by norm_num

private theorem ecPrime288164057 : Nat.Prime 288164057 := by
  refine fastPratt 288164057 3 29 [2, 2, 2, 23, 271, 5779] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime271 | exact ecPrime5779

private theorem ecPrime60514451971 : Nat.Prime 60514451971 := by
  refine fastPratt 60514451971 12 36 [2, 3, 5, 7, 288164057] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime288164057

private theorem ecPrime11618774778433 : Nat.Prime 11618774778433 := by
  refine fastPratt 11618774778433 15 44 [2, 2, 2, 2, 2, 2, 3, 60514451971] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime60514451971

public theorem primeLeaf : Nat.Prime 11618774778433 := ecPrime11618774778433

end TailCertificate.DNew.P3098F0

public theorem TailCertificate.DNew.prime_11618774778433 : Nat.Prime 11618774778433 := TailCertificate.DNew.P3098F0.primeLeaf

#print axioms TailCertificate.DNew.prime_11618774778433


namespace TailCertificate.DNew.P3098F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime2647 : Nat.Prime 2647 := by norm_num

private theorem ecPrime16369049 : Nat.Prime 16369049 := by
  refine fastPratt 16369049 3 24 [2, 2, 2, 773, 2647] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime773 | exact ecPrime2647

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime335261 : Nat.Prime 335261 := by norm_num

private theorem ecPrime86497339 : Nat.Prime 86497339 := by
  refine fastPratt 86497339 2 27 [2, 3, 43, 335261] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime335261

private theorem ecPrime683733927881231630249210891 : Nat.Prime 683733927881231630249210891 := by
  refine partialOrder 683733927881231630249210891 80120798963095607622169726 14158791804606110 54 [2, 5, 16369049, 86497339] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime16369049 | exact ecPrime86497339

public theorem primeLeaf : Nat.Prime 683733927881231630249210891 := ecPrime683733927881231630249210891

end TailCertificate.DNew.P3098F1

public theorem TailCertificate.DNew.prime_683733927881231630249210891 : Nat.Prime 683733927881231630249210891 := TailCertificate.DNew.P3098F1.primeLeaf

#print axioms TailCertificate.DNew.prime_683733927881231630249210891


namespace TailCertificate.DNew.P3098F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime6521 : Nat.Prime 6521 := by norm_num

private theorem ecPrime261223 : Nat.Prime 261223 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime2137 : Nat.Prime 2137 := by norm_num

private theorem ecPrime2699 : Nat.Prime 2699 := by norm_num

private theorem ecPrime6709 : Nat.Prime 6709 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime12161 : Nat.Prime 12161 := by norm_num

private theorem ecPrime257642947 : Nat.Prime 257642947 := by
  refine fastPratt 257642947 7 28 [2, 3, 3, 11, 107, 12161] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime107 | exact ecPrime12161

private theorem ecPrime12700601075562542080254909332929851089858285194004563 : Nat.Prime 12700601075562542080254909332929851089858285194004563 := by
  refine blsCheck 12700601075562542080254909332929851089858285194004563 10110855379101741631485200344433846601558829332236853 43954491856513046203490706 25221926191205423732727541 6 25221926191205423732727540 86 [2, 3, 3, 13, 83, 227, 2137, 2699, 6709, 257642947] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime83 | exact ecPrime227 | exact ecPrime2137 | exact ecPrime2699 | exact ecPrime6709 | exact ecPrime257642947

private theorem ecPrime206005144130710258381351443466439934679430367038033193901118556139 : Nat.Prime 206005144130710258381351443466439934679430367038033193901118556139 := by
  refine fastPratt 206005144130710258381351443466439934679430367038033193901118556139 2 217 [2, 3, 3, 23, 23, 6521, 261223, 12700601075562542080254909332929851089858285194004563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime6521 | exact ecPrime261223 | exact ecPrime12700601075562542080254909332929851089858285194004563

public theorem primeLeaf : Nat.Prime 206005144130710258381351443466439934679430367038033193901118556139 := ecPrime206005144130710258381351443466439934679430367038033193901118556139

end TailCertificate.DNew.P3098F2

public theorem TailCertificate.DNew.prime_206005144130710258381351443466439934679430367038033193901118556139 : Nat.Prime 206005144130710258381351443466439934679430367038033193901118556139 := TailCertificate.DNew.P3098F2.primeLeaf

#print axioms TailCertificate.DNew.prime_206005144130710258381351443466439934679430367038033193901118556139

