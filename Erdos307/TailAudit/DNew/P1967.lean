module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1967F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime550997 : Nat.Prime 550997 := by norm_num

private theorem ecPrime3305983 : Nat.Prime 3305983 := by
  refine fastPratt 3305983 6 22 [2, 3, 550997] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime550997

public theorem primeLeaf : Nat.Prime 3305983 := ecPrime3305983

end TailCertificate.DNew.P1967F0

public theorem TailCertificate.DNew.prime_3305983 : Nat.Prime 3305983 := TailCertificate.DNew.P1967F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3305983


namespace TailCertificate.DNew.P1967F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime3617 : Nat.Prime 3617 := by norm_num

private theorem ecPrime657071 : Nat.Prime 657071 := by norm_num

private theorem ecPrime4002237858989 : Nat.Prime 4002237858989 := by
  refine fastPratt 4002237858989 2 42 [2, 2, 421, 3617, 657071] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime421 | exact ecPrime3617 | exact ecPrime657071

public theorem primeLeaf : Nat.Prime 4002237858989 := ecPrime4002237858989

end TailCertificate.DNew.P1967F1

public theorem TailCertificate.DNew.prime_4002237858989 : Nat.Prime 4002237858989 := TailCertificate.DNew.P1967F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4002237858989


namespace TailCertificate.DNew.P1967F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime307 : Nat.Prime 307 := by norm_num

private theorem ecPrime13049 : Nat.Prime 13049 := by norm_num

private theorem ecPrime8012087 : Nat.Prime 8012087 := by
  refine fastPratt 8012087 5 23 [2, 307, 13049] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime307 | exact ecPrime13049

private theorem ecPrime19148887931 : Nat.Prime 19148887931 := by
  refine fastPratt 19148887931 2 35 [2, 5, 239, 8012087] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime239 | exact ecPrime8012087

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime6247 : Nat.Prime 6247 := by norm_num

private theorem ecPrime20240281 : Nat.Prime 20240281 := by
  refine fastPratt 20240281 11 25 [2, 2, 2, 3, 3, 3, 3, 5, 6247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime6247

private theorem ecPrime121441687 : Nat.Prime 121441687 := by
  refine fastPratt 121441687 3 27 [2, 3, 20240281] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime20240281

private theorem ecPrime42990357199 : Nat.Prime 42990357199 := by
  refine fastPratt 42990357199 3 36 [2, 3, 59, 121441687] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime121441687

private theorem ecPrime67450368069550315762445549546795397710483136289 : Nat.Prime 67450368069550315762445549546795397710483136289 := by
  refine partialOrder 67450368069550315762445549546795397710483136289 23743409205697051654471245243901099559502049927 4504646335745920677151968 82 [2, 2, 2, 2, 2, 3, 3, 19, 19148887931, 42990357199] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime19148887931 | exact ecPrime42990357199

public theorem primeLeaf : Nat.Prime 67450368069550315762445549546795397710483136289 := ecPrime67450368069550315762445549546795397710483136289

end TailCertificate.DNew.P1967F2

public theorem TailCertificate.DNew.prime_67450368069550315762445549546795397710483136289 : Nat.Prime 67450368069550315762445549546795397710483136289 := TailCertificate.DNew.P1967F2.primeLeaf

#print axioms TailCertificate.DNew.prime_67450368069550315762445549546795397710483136289


namespace TailCertificate.DNew.P1967F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5737 : Nat.Prime 5737 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime55813 : Nat.Prime 55813 := by norm_num

private theorem ecPrime1227887 : Nat.Prime 1227887 := by
  refine fastPratt 1227887 5 21 [2, 11, 55813] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime55813

private theorem ecPrime1863932467 : Nat.Prime 1863932467 := by
  refine fastPratt 1863932467 2 31 [2, 3, 11, 23, 1227887] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime23 | exact ecPrime1227887

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime2113 : Nat.Prime 2113 := by norm_num

private theorem ecPrime63599 : Nat.Prime 63599 := by norm_num

private theorem ecPrime5087921 : Nat.Prime 5087921 := by
  refine fastPratt 5087921 6 23 [2, 2, 2, 2, 5, 63599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime63599

private theorem ecPrime322523312191 : Nat.Prime 322523312191 := by
  refine fastPratt 322523312191 6 39 [2, 3, 5, 2113, 5087921] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime2113 | exact ecPrime5087921

private theorem ecPrime735702570159455393267802354739755517653101223947 : Nat.Prime 735702570159455393267802354739755517653101223947 := by
  refine partialOrder 735702570159455393267802354739755517653101223947 652012103629648156864644688028952420170921307999 6897729035510704032830378 83 [2, 5737, 1863932467, 322523312191] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5737 | exact ecPrime1863932467 | exact ecPrime322523312191

public theorem primeLeaf : Nat.Prime 735702570159455393267802354739755517653101223947 := ecPrime735702570159455393267802354739755517653101223947

end TailCertificate.DNew.P1967F3

public theorem TailCertificate.DNew.prime_735702570159455393267802354739755517653101223947 : Nat.Prime 735702570159455393267802354739755517653101223947 := TailCertificate.DNew.P1967F3.primeLeaf

#print axioms TailCertificate.DNew.prime_735702570159455393267802354739755517653101223947

