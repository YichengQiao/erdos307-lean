module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2026F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime6329 : Nat.Prime 6329 := by norm_num

public theorem primeLeaf : Nat.Prime 6329 := ecPrime6329

end TailCertificate.DNew.P2026F0

public theorem TailCertificate.DNew.prime_6329 : Nat.Prime 6329 := TailCertificate.DNew.P2026F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6329


namespace TailCertificate.DNew.P2026F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime20393 : Nat.Prime 20393 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime1415179 : Nat.Prime 1415179 := by
  refine fastPratt 1415179 2 21 [2, 3, 3, 3, 73, 359] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime359

private theorem ecPrime1347865546686289 : Nat.Prime 1347865546686289 := by
  refine fastPratt 1347865546686289 13 51 [2, 2, 2, 2, 3, 7, 139, 20393, 1415179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime139 | exact ecPrime20393 | exact ecPrime1415179

private theorem ecPrime5415723766585509203 : Nat.Prime 5415723766585509203 := by
  refine fastPratt 5415723766585509203 2 63 [2, 7, 7, 41, 1347865546686289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime41 | exact ecPrime1347865546686289

public theorem primeLeaf : Nat.Prime 5415723766585509203 := ecPrime5415723766585509203

end TailCertificate.DNew.P2026F1

public theorem TailCertificate.DNew.prime_5415723766585509203 : Nat.Prime 5415723766585509203 := TailCertificate.DNew.P2026F1.primeLeaf

#print axioms TailCertificate.DNew.prime_5415723766585509203


namespace TailCertificate.DNew.P2026F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime15907 : Nat.Prime 15907 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime89657 : Nat.Prime 89657 := by norm_num

private theorem ecPrime218583767 : Nat.Prime 218583767 := by
  refine fastPratt 218583767 5 28 [2, 23, 53, 89657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime53 | exact ecPrime89657

private theorem ecPrime6954023963339 : Nat.Prime 6954023963339 := by
  refine fastPratt 6954023963339 2 43 [2, 15907, 218583767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime15907 | exact ecPrime218583767

private theorem ecPrime131111112172601799289 : Nat.Prime 131111112172601799289 := by
  refine fastPratt 131111112172601799289 11 67 [2, 2, 2, 3, 3, 3, 191, 457, 6954023963339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime191 | exact ecPrime457 | exact ecPrime6954023963339

public theorem primeLeaf : Nat.Prime 131111112172601799289 := ecPrime131111112172601799289

end TailCertificate.DNew.P2026F2

public theorem TailCertificate.DNew.prime_131111112172601799289 : Nat.Prime 131111112172601799289 := TailCertificate.DNew.P2026F2.primeLeaf

#print axioms TailCertificate.DNew.prime_131111112172601799289


namespace TailCertificate.DNew.P2026F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime23159 : Nat.Prime 23159 := by norm_num

private theorem ecPrime596047 : Nat.Prime 596047 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime449 : Nat.Prime 449 := by norm_num

private theorem ecPrime2179 : Nat.Prime 2179 := by norm_num

private theorem ecPrime82993753 : Nat.Prime 82993753 := by
  refine fastPratt 82993753 7 27 [2, 2, 2, 3, 3, 23, 23, 2179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime2179

private theorem ecPrime137728465078513 : Nat.Prime 137728465078513 := by
  refine fastPratt 137728465078513 5 47 [2, 2, 2, 2, 3, 7, 11, 449, 82993753] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime449 | exact ecPrime82993753

private theorem ecPrime9371525015260233517333935562131095240666311758014060114450388212653 : Nat.Prime 9371525015260233517333935562131095240666311758014060114450388212653 := by
  refine blsCheck 9371525015260233517333935562131095240666311758014060114450388212653 700657860648471318607227373095206526062574047278462425447806167084 2360745072667380740127387366876 2133929090243572608606105190469 1681558 2133929090243572608606105190468 101 [2, 2, 3, 11, 23, 409, 23159, 596047, 137728465078513] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime23 | exact ecPrime409 | exact ecPrime23159 | exact ecPrime596047 | exact ecPrime137728465078513

public theorem primeLeaf : Nat.Prime 9371525015260233517333935562131095240666311758014060114450388212653 := ecPrime9371525015260233517333935562131095240666311758014060114450388212653

end TailCertificate.DNew.P2026F3

public theorem TailCertificate.DNew.prime_9371525015260233517333935562131095240666311758014060114450388212653 : Nat.Prime 9371525015260233517333935562131095240666311758014060114450388212653 := TailCertificate.DNew.P2026F3.primeLeaf

#print axioms TailCertificate.DNew.prime_9371525015260233517333935562131095240666311758014060114450388212653

