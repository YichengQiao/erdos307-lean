module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1140F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime2689 : Nat.Prime 2689 := by norm_num

private theorem ecPrime27169657 : Nat.Prime 27169657 := by
  refine fastPratt 27169657 5 25 [2, 2, 2, 3, 421, 2689] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime421 | exact ecPrime2689

public theorem primeLeaf : Nat.Prime 27169657 := ecPrime27169657

end TailCertificate.DNew.P1140F0

public theorem TailCertificate.DNew.prime_27169657 : Nat.Prime 27169657 := TailCertificate.DNew.P1140F0.primeLeaf

#print axioms TailCertificate.DNew.prime_27169657


namespace TailCertificate.DNew.P1140F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime70199 : Nat.Prime 70199 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime34781 : Nat.Prime 34781 := by norm_num

private theorem ecPrime66014339 : Nat.Prime 66014339 := by
  refine fastPratt 66014339 2 26 [2, 13, 73, 34781] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime73 | exact ecPrime34781

private theorem ecPrime5545204477 : Nat.Prime 5545204477 := by
  refine fastPratt 5545204477 2 33 [2, 2, 3, 7, 66014339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime66014339

private theorem ecPrime19463390454046151 : Nat.Prime 19463390454046151 := by
  refine fastPratt 19463390454046151 7 55 [2, 5, 5, 70199, 5545204477] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime70199 | exact ecPrime5545204477

public theorem primeLeaf : Nat.Prime 19463390454046151 := ecPrime19463390454046151

end TailCertificate.DNew.P1140F1

public theorem TailCertificate.DNew.prime_19463390454046151 : Nat.Prime 19463390454046151 := TailCertificate.DNew.P1140F1.primeLeaf

#print axioms TailCertificate.DNew.prime_19463390454046151


namespace TailCertificate.DNew.P1140F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1667 : Nat.Prime 1667 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime16811 : Nat.Prime 16811 := by norm_num

private theorem ecPrime118719283 : Nat.Prime 118719283 := by
  refine fastPratt 118719283 7 27 [2, 3, 11, 107, 16811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime107 | exact ecPrime16811

private theorem ecPrime80358187813316960494537 : Nat.Prime 80358187813316960494537 := by
  refine partialOrder 80358187813316960494537 2376127196135820977113 270734101233048 48 [2, 2, 2, 3, 3, 19, 1667, 118719283] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime1667 | exact ecPrime118719283

public theorem primeLeaf : Nat.Prime 80358187813316960494537 := ecPrime80358187813316960494537

end TailCertificate.DNew.P1140F2

public theorem TailCertificate.DNew.prime_80358187813316960494537 : Nat.Prime 80358187813316960494537 := TailCertificate.DNew.P1140F2.primeLeaf

#print axioms TailCertificate.DNew.prime_80358187813316960494537


namespace TailCertificate.DNew.P1140F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime547 : Nat.Prime 547 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime1193 : Nat.Prime 1193 := by norm_num

private theorem ecPrime12054073 : Nat.Prime 12054073 := by
  refine fastPratt 12054073 5 24 [2, 2, 2, 3, 421, 1193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime421 | exact ecPrime1193

private theorem ecPrime24029 : Nat.Prime 24029 := by norm_num

private theorem ecPrime131783 : Nat.Prime 131783 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime997 : Nat.Prime 997 := by norm_num

private theorem ecPrime3329 : Nat.Prime 3329 := by norm_num

private theorem ecPrime19914079 : Nat.Prime 19914079 := by
  refine fastPratt 19914079 6 25 [2, 3, 997, 3329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime997 | exact ecPrime3329

private theorem ecPrime2588830271 : Nat.Prime 2588830271 := by
  refine fastPratt 2588830271 11 32 [2, 5, 13, 19914079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime19914079

private theorem ecPrime5458621113651089 : Nat.Prime 5458621113651089 := by
  refine fastPratt 5458621113651089 3 53 [2, 2, 2, 2, 131783, 2588830271] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime131783 | exact ecPrime2588830271

private theorem ecPrime1573982480879064210973 : Nat.Prime 1573982480879064210973 := by
  refine fastPratt 1573982480879064210973 2 71 [2, 2, 3, 24029, 5458621113651089] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime24029 | exact ecPrime5458621113651089

private theorem ecPrime3755547240705573495736811800549768755558274585153682938518961409 : Nat.Prime 3755547240705573495736811800549768755558274585153682938518961409 := by
  refine partialOrder 3755547240705573495736811800549768755558274585153682938518961409 1429268326898558418075297824648885017749717223646478551301287534 1384199622143031040816953327617439488 121 [2, 2, 2, 2, 2, 2, 2, 2, 521, 547, 12054073, 1573982480879064210973] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime521 | exact ecPrime547 | exact ecPrime12054073 | exact ecPrime1573982480879064210973

public theorem primeLeaf : Nat.Prime 3755547240705573495736811800549768755558274585153682938518961409 := ecPrime3755547240705573495736811800549768755558274585153682938518961409

end TailCertificate.DNew.P1140F3

public theorem TailCertificate.DNew.prime_3755547240705573495736811800549768755558274585153682938518961409 : Nat.Prime 3755547240705573495736811800549768755558274585153682938518961409 := TailCertificate.DNew.P1140F3.primeLeaf

#print axioms TailCertificate.DNew.prime_3755547240705573495736811800549768755558274585153682938518961409

