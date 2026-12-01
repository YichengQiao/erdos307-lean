module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2770F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime11944561 : Nat.Prime 11944561 := by
  refine fastPratt 11944561 7 24 [2, 2, 2, 2, 3, 5, 157, 317] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime157 | exact ecPrime317

private theorem ecPrime354395124871 : Nat.Prime 354395124871 := by
  refine fastPratt 354395124871 6 39 [2, 3, 5, 23, 43, 11944561] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime43 | exact ecPrime11944561

public theorem primeLeaf : Nat.Prime 354395124871 := ecPrime354395124871

end TailCertificate.DNew.P2770F0

public theorem TailCertificate.DNew.prime_354395124871 : Nat.Prime 354395124871 := TailCertificate.DNew.P2770F0.primeLeaf

#print axioms TailCertificate.DNew.prime_354395124871


namespace TailCertificate.DNew.P2770F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime1087 : Nat.Prime 1087 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime1199851 : Nat.Prime 1199851 := by
  refine fastPratt 1199851 2 21 [2, 3, 5, 5, 19, 421] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime421

private theorem ecPrime7992188097410821 : Nat.Prime 7992188097410821 := by
  refine fastPratt 7992188097410821 2 53 [2, 2, 3, 5, 41, 47, 53, 1087, 1199851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime41 | exact ecPrime47 | exact ecPrime53 | exact ecPrime1087 | exact ecPrime1199851

public theorem primeLeaf : Nat.Prime 7992188097410821 := ecPrime7992188097410821

end TailCertificate.DNew.P2770F1

public theorem TailCertificate.DNew.prime_7992188097410821 : Nat.Prime 7992188097410821 := TailCertificate.DNew.P2770F1.primeLeaf

#print axioms TailCertificate.DNew.prime_7992188097410821


namespace TailCertificate.DNew.P2770F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime16097 : Nat.Prime 16097 := by norm_num

private theorem ecPrime16673 : Nat.Prime 16673 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime6329 : Nat.Prime 6329 := by norm_num

private theorem ecPrime1974649 : Nat.Prime 1974649 := by
  refine fastPratt 1974649 11 21 [2, 2, 2, 3, 13, 6329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime6329

private theorem ecPrime2837 : Nat.Prime 2837 := by norm_num

private theorem ecPrime3181 : Nat.Prime 3181 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime9397 : Nat.Prime 9397 := by norm_num

private theorem ecPrime1785431 : Nat.Prime 1785431 := by
  refine fastPratt 1785431 17 21 [2, 5, 19, 9397] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime9397

private theorem ecPrime64450466812829 : Nat.Prime 64450466812829 := by
  refine fastPratt 64450466812829 2 46 [2, 2, 2837, 3181, 1785431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2837 | exact ecPrime3181 | exact ecPrime1785431

private theorem ecPrime236485932108308603079031775042148540812427665349298852493688903584232174990455270550247 : Nat.Prime 236485932108308603079031775042148540812427665349298852493688903584232174990455270550247 := by
  refine blsCheck 236485932108308603079031775042148540812427665349298852493688903584232174990455270550247 210518719009921186254348932561068588883294150347975046507640132408581907242347450983199 26437210670721120777212608525374 1565179375387895012661689003081 338356128616727567530702 1565179375387895012661689003080 105 [2, 3, 3, 43, 16097, 16673, 1974649, 64450466812829] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime16097 | exact ecPrime16673 | exact ecPrime1974649 | exact ecPrime64450466812829

public theorem primeLeaf : Nat.Prime 236485932108308603079031775042148540812427665349298852493688903584232174990455270550247 := ecPrime236485932108308603079031775042148540812427665349298852493688903584232174990455270550247

end TailCertificate.DNew.P2770F2

public theorem TailCertificate.DNew.prime_236485932108308603079031775042148540812427665349298852493688903584232174990455270550247 : Nat.Prime 236485932108308603079031775042148540812427665349298852493688903584232174990455270550247 := TailCertificate.DNew.P2770F2.primeLeaf

#print axioms TailCertificate.DNew.prime_236485932108308603079031775042148540812427665349298852493688903584232174990455270550247

