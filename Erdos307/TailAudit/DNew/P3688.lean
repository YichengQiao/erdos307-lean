module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3688F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime325877 : Nat.Prime 325877 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime3176801 : Nat.Prime 3176801 := by
  refine fastPratt 3176801 3 22 [2, 2, 2, 2, 2, 5, 5, 11, 19, 19] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime19

private theorem ecPrime165639420716321 : Nat.Prime 165639420716321 := by
  refine fastPratt 165639420716321 3 48 [2, 2, 2, 2, 2, 5, 325877, 3176801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime325877 | exact ecPrime3176801

public theorem primeLeaf : Nat.Prime 165639420716321 := ecPrime165639420716321

end TailCertificate.DNew.P3688F0

public theorem TailCertificate.DNew.prime_165639420716321 : Nat.Prime 165639420716321 := TailCertificate.DNew.P3688F0.primeLeaf

#print axioms TailCertificate.DNew.prime_165639420716321


namespace TailCertificate.DNew.P3688F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime30491 : Nat.Prime 30491 := by norm_num

private theorem ecPrime1463569 : Nat.Prime 1463569 := by
  refine fastPratt 1463569 17 21 [2, 2, 2, 2, 3, 30491] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime30491

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime10303 : Nat.Prime 10303 := by norm_num

private theorem ecPrime6964829 : Nat.Prime 6964829 := by
  refine fastPratt 6964829 2 23 [2, 2, 13, 13, 10303] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime10303

private theorem ecPrime13929659 : Nat.Prime 13929659 := by
  refine fastPratt 13929659 2 24 [2, 6964829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime6964829

private theorem ecPrime72210814543303283 : Nat.Prime 72210814543303283 := by
  refine fastPratt 72210814543303283 2 57 [2, 7, 11, 23, 1463569, 13929659] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime23 | exact ecPrime1463569 | exact ecPrime13929659

public theorem primeLeaf : Nat.Prime 72210814543303283 := ecPrime72210814543303283

end TailCertificate.DNew.P3688F1

public theorem TailCertificate.DNew.prime_72210814543303283 : Nat.Prime 72210814543303283 := TailCertificate.DNew.P3688F1.primeLeaf

#print axioms TailCertificate.DNew.prime_72210814543303283


namespace TailCertificate.DNew.P3688F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime22877 : Nat.Prime 22877 := by norm_num

private theorem ecPrime21001087 : Nat.Prime 21001087 := by
  refine fastPratt 21001087 6 25 [2, 3, 3, 3, 17, 22877] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime22877

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime757 : Nat.Prime 757 := by norm_num

private theorem ecPrime2282286871 : Nat.Prime 2282286871 := by
  refine fastPratt 2282286871 7 32 [2, 3, 3, 5, 139, 241, 757] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime139 | exact ecPrime241 | exact ecPrime757

private theorem ecPrime812986907542947016624088321443291233949132773077412161934977908781558243281 : Nat.Prime 812986907542947016624088321443291233949132773077412161934977908781558243281 := by
  refine blsCheck 812986907542947016624088321443291233949132773077412161934977908781558243281 269224860594699433485870750551597646008956219848895060933963330969372026138 10713468687028488644363760 5589871312768445089040563 7083099498230358534220089 5589871312768445089040560 84 [2, 2, 2, 2, 3, 5, 11, 11, 43, 179, 21001087, 2282286871] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime43 | exact ecPrime179 | exact ecPrime21001087 | exact ecPrime2282286871

public theorem primeLeaf : Nat.Prime 812986907542947016624088321443291233949132773077412161934977908781558243281 := ecPrime812986907542947016624088321443291233949132773077412161934977908781558243281

end TailCertificate.DNew.P3688F2

public theorem TailCertificate.DNew.prime_812986907542947016624088321443291233949132773077412161934977908781558243281 : Nat.Prime 812986907542947016624088321443291233949132773077412161934977908781558243281 := TailCertificate.DNew.P3688F2.primeLeaf

#print axioms TailCertificate.DNew.prime_812986907542947016624088321443291233949132773077412161934977908781558243281

