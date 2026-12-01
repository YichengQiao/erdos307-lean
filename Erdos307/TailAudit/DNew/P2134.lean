module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2134F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime209953 : Nat.Prime 209953 := by norm_num

private theorem ecPrime51228533 : Nat.Prime 51228533 := by
  refine fastPratt 51228533 2 26 [2, 2, 61, 209953] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime209953

private theorem ecPrime307371199 : Nat.Prime 307371199 := by
  refine fastPratt 307371199 3 29 [2, 3, 51228533] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime51228533

public theorem primeLeaf : Nat.Prime 307371199 := ecPrime307371199

end TailCertificate.DNew.P2134F0

public theorem TailCertificate.DNew.prime_307371199 : Nat.Prime 307371199 := TailCertificate.DNew.P2134F0.primeLeaf

#print axioms TailCertificate.DNew.prime_307371199


namespace TailCertificate.DNew.P2134F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime6427 : Nat.Prime 6427 := by norm_num

private theorem ecPrime102829 : Nat.Prime 102829 := by norm_num

private theorem ecPrime4801968488479 : Nat.Prime 4801968488479 := by
  refine fastPratt 4801968488479 6 43 [2, 3, 7, 173, 6427, 102829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime173 | exact ecPrime6427 | exact ecPrime102829

private theorem ecPrime1127517732775411725617958071 : Nat.Prime 1127517732775411725617958071 := by
  refine partialOrder 1127517732775411725617958071 866025948208215175522653459 48019684884790 46 [2, 5, 4801968488479] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime4801968488479

public theorem primeLeaf : Nat.Prime 1127517732775411725617958071 := ecPrime1127517732775411725617958071

end TailCertificate.DNew.P2134F1

public theorem TailCertificate.DNew.prime_1127517732775411725617958071 : Nat.Prime 1127517732775411725617958071 := TailCertificate.DNew.P2134F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1127517732775411725617958071


namespace TailCertificate.DNew.P2134F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime1424718349 : Nat.Prime 1424718349 := by
  refine fastPratt 1424718349 7 31 [2, 2, 3, 23, 41, 137, 919] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime41 | exact ecPrime137 | exact ecPrime919

private theorem ecPrime80569546693844043441159583 : Nat.Prime 80569546693844043441159583 := by
  refine blsCheck 80569546693844043441159583 15305905918471481266735228 59838170658 38705461621 22501 38705461620 36 [2, 3, 7, 1424718349] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1424718349

private theorem ecPrime3706199147916825998293340819 : Nat.Prime 3706199147916825998293340819 := by
  refine fastPratt 3706199147916825998293340819 2 92 [2, 23, 80569546693844043441159583] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime80569546693844043441159583

public theorem primeLeaf : Nat.Prime 3706199147916825998293340819 := ecPrime3706199147916825998293340819

end TailCertificate.DNew.P2134F2

public theorem TailCertificate.DNew.prime_3706199147916825998293340819 : Nat.Prime 3706199147916825998293340819 := TailCertificate.DNew.P2134F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3706199147916825998293340819


namespace TailCertificate.DNew.P2134F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime194101 : Nat.Prime 194101 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime463 : Nat.Prime 463 := by norm_num

private theorem ecPrime3167 : Nat.Prime 3167 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime4416259 : Nat.Prime 4416259 := by
  refine fastPratt 4416259 3 23 [2, 3, 7, 11, 11, 11, 79] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime79

private theorem ecPrime14572491041008878108486770520197174963831 : Nat.Prime 14572491041008878108486770520197174963831 := by
  refine blsCheck 14572491041008878108486770520197174963831 661204623078570950399976174436317233960 10814341032942130 1116877178818041 124604485 1116877178818040 54 [2, 5, 167, 463, 3167, 4416259] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime167 | exact ecPrime463 | exact ecPrime3167 | exact ecPrime4416259

private theorem ecPrime22628280668406913997883125157926334861236487449 : Nat.Prime 22628280668406913997883125157926334861236487449 := by
  refine fastPratt 22628280668406913997883125157926334861236487449 3 154 [2, 2, 2, 194101, 14572491041008878108486770520197174963831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime194101 | exact ecPrime14572491041008878108486770520197174963831

public theorem primeLeaf : Nat.Prime 22628280668406913997883125157926334861236487449 := ecPrime22628280668406913997883125157926334861236487449

end TailCertificate.DNew.P2134F3

public theorem TailCertificate.DNew.prime_22628280668406913997883125157926334861236487449 : Nat.Prime 22628280668406913997883125157926334861236487449 := TailCertificate.DNew.P2134F3.primeLeaf

#print axioms TailCertificate.DNew.prime_22628280668406913997883125157926334861236487449

