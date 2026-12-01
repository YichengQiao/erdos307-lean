module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3008F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime27767 : Nat.Prime 27767 := by norm_num

private theorem ecPrime152829569 : Nat.Prime 152829569 := by
  refine fastPratt 152829569 3 28 [2, 2, 2, 2, 2, 2, 2, 43, 27767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime27767

private theorem ecPrime305659139 : Nat.Prime 305659139 := by
  refine fastPratt 305659139 2 29 [2, 152829569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime152829569

public theorem primeLeaf : Nat.Prime 305659139 := ecPrime305659139

end TailCertificate.DNew.P3008F0

public theorem TailCertificate.DNew.prime_305659139 : Nat.Prime 305659139 := TailCertificate.DNew.P3008F0.primeLeaf

#print axioms TailCertificate.DNew.prime_305659139


namespace TailCertificate.DNew.P3008F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime1021 : Nat.Prime 1021 := by norm_num

private theorem ecPrime991 : Nat.Prime 991 := by norm_num

private theorem ecPrime5503 : Nat.Prime 5503 := by norm_num

private theorem ecPrime87255569 : Nat.Prime 87255569 := by
  refine fastPratt 87255569 3 27 [2, 2, 2, 2, 991, 5503] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime991 | exact ecPrime5503

private theorem ecPrime178175871899 : Nat.Prime 178175871899 := by
  refine fastPratt 178175871899 2 38 [2, 1021, 87255569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1021 | exact ecPrime87255569

private theorem ecPrime537022077903587 : Nat.Prime 537022077903587 := by
  refine fastPratt 537022077903587 2 49 [2, 11, 137, 178175871899] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime137 | exact ecPrime178175871899

private theorem ecPrime115996768827174793 : Nat.Prime 115996768827174793 := by
  refine fastPratt 115996768827174793 5 57 [2, 2, 2, 3, 3, 3, 537022077903587] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime537022077903587

public theorem primeLeaf : Nat.Prime 115996768827174793 := ecPrime115996768827174793

end TailCertificate.DNew.P3008F1

public theorem TailCertificate.DNew.prime_115996768827174793 : Nat.Prime 115996768827174793 := TailCertificate.DNew.P3008F1.primeLeaf

#print axioms TailCertificate.DNew.prime_115996768827174793


namespace TailCertificate.DNew.P3008F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime124231 : Nat.Prime 124231 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime820093 : Nat.Prime 820093 := by norm_num

private theorem ecPrime18042047 : Nat.Prime 18042047 := by
  refine fastPratt 18042047 5 25 [2, 11, 820093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime820093

private theorem ecPrime17254684151608839133807288243 : Nat.Prime 17254684151608839133807288243 := by
  refine partialOrder 17254684151608839133807288243 12999246193693114205666672912 363103809618834 49 [2, 3, 3, 3, 3, 124231, 18042047] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime124231 | exact ecPrime18042047

public theorem primeLeaf : Nat.Prime 17254684151608839133807288243 := ecPrime17254684151608839133807288243

end TailCertificate.DNew.P3008F2

public theorem TailCertificate.DNew.prime_17254684151608839133807288243 : Nat.Prime 17254684151608839133807288243 := TailCertificate.DNew.P3008F2.primeLeaf

#print axioms TailCertificate.DNew.prime_17254684151608839133807288243


namespace TailCertificate.DNew.P3008F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime128377 : Nat.Prime 128377 := by norm_num

private theorem ecPrime1732832747 : Nat.Prime 1732832747 := by
  refine fastPratt 1732832747 2 31 [2, 17, 397, 128377] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime397 | exact ecPrime128377

private theorem ecPrime10396996483 : Nat.Prime 10396996483 := by
  refine fastPratt 10396996483 2 34 [2, 3, 1732832747] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1732832747

private theorem ecPrime336155690288357 : Nat.Prime 336155690288357 := by
  refine fastPratt 336155690288357 2 49 [2, 2, 59, 137, 10396996483] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime137 | exact ecPrime10396996483

private theorem ecPrime3301 : Nat.Prime 3301 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime343193 : Nat.Prime 343193 := by norm_num

private theorem ecPrime443227 : Nat.Prime 443227 := by norm_num

private theorem ecPrime1219637253756599 : Nat.Prime 1219637253756599 := by
  refine fastPratt 1219637253756599 13 51 [2, 19, 211, 343193, 443227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime211 | exact ecPrime343193 | exact ecPrime443227

private theorem ecPrime43724303418241696926008312206775313439151 : Nat.Prime 43724303418241696926008312206775313439151 := by
  refine blsCheck 43724303418241696926008312206775313439151 3295580450782955882621692182362766287622 201301128732526664950 15907307670923222367 1 15907307670923222366 68 [2, 5, 5, 3301, 1219637253756599] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime3301 | exact ecPrime1219637253756599

private theorem ecPrime1035780279352592566873021037870752563110066251003413277996291 : Nat.Prime 1035780279352592566873021037870752563110066251003413277996291 := by
  refine fastPratt 1035780279352592566873021037870752563110066251003413277996291 3 200 [2, 3, 3, 3, 3, 3, 5, 29, 336155690288357, 43724303418241696926008312206775313439151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime336155690288357 | exact ecPrime43724303418241696926008312206775313439151

public theorem primeLeaf : Nat.Prime 1035780279352592566873021037870752563110066251003413277996291 := ecPrime1035780279352592566873021037870752563110066251003413277996291

end TailCertificate.DNew.P3008F3

public theorem TailCertificate.DNew.prime_1035780279352592566873021037870752563110066251003413277996291 : Nat.Prime 1035780279352592566873021037870752563110066251003413277996291 := TailCertificate.DNew.P3008F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1035780279352592566873021037870752563110066251003413277996291

