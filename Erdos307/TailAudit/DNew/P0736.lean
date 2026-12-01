module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0736F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime4733 : Nat.Prime 4733 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime41467 : Nat.Prime 41467 := by norm_num

private theorem ecPrime1409879 : Nat.Prime 1409879 := by
  refine fastPratt 1409879 7 21 [2, 17, 41467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime41467

private theorem ecPrime28197581 : Nat.Prime 28197581 := by
  refine fastPratt 28197581 3 25 [2, 2, 5, 1409879] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1409879

private theorem ecPrime34966297528727 : Nat.Prime 34966297528727 := by
  refine fastPratt 34966297528727 5 45 [2, 131, 4733, 28197581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime131 | exact ecPrime4733 | exact ecPrime28197581

public theorem primeLeaf : Nat.Prime 34966297528727 := ecPrime34966297528727

end TailCertificate.DNew.P0736F0

public theorem TailCertificate.DNew.prime_34966297528727 : Nat.Prime 34966297528727 := TailCertificate.DNew.P0736F0.primeLeaf

#print axioms TailCertificate.DNew.prime_34966297528727


namespace TailCertificate.DNew.P0736F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime447257 : Nat.Prime 447257 := by norm_num

private theorem ecPrime5406940025285219181606889 : Nat.Prime 5406940025285219181606889 := by
  refine blsCheck 5406940025285219181606889 1556231558057341499631555 13299634152 4810314433 30568 4810314432 34 [2, 2, 2, 3, 3, 7, 59, 447257] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime59 | exact ecPrime447257

public theorem primeLeaf : Nat.Prime 5406940025285219181606889 := ecPrime5406940025285219181606889

end TailCertificate.DNew.P0736F1

public theorem TailCertificate.DNew.prime_5406940025285219181606889 : Nat.Prime 5406940025285219181606889 := TailCertificate.DNew.P0736F1.primeLeaf

#print axioms TailCertificate.DNew.prime_5406940025285219181606889


namespace TailCertificate.DNew.P0736F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime113489 : Nat.Prime 113489 := by norm_num

private theorem ecPrime62191973 : Nat.Prime 62191973 := by
  refine fastPratt 62191973 2 26 [2, 2, 137, 113489] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime137 | exact ecPrime113489

private theorem ecPrime124383947 : Nat.Prime 124383947 := by
  refine fastPratt 124383947 2 27 [2, 62191973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime62191973

private theorem ecPrime28663 : Nat.Prime 28663 := by norm_num

private theorem ecPrime4643407 : Nat.Prime 4643407 := by
  refine fastPratt 4643407 5 23 [2, 3, 3, 3, 3, 28663] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime28663

private theorem ecPrime919394587 : Nat.Prime 919394587 := by
  refine fastPratt 919394587 2 30 [2, 3, 3, 11, 4643407] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime4643407

private theorem ecPrime2870549375454918526542027441562603 : Nat.Prime 2870549375454918526542027441562603 := by
  refine partialOrder 2870549375454918526542027441562603 1492641359892488555465785432097242 22642869661135988022 65 [2, 3, 3, 11, 124383947, 919394587] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime124383947 | exact ecPrime919394587

private theorem ecPrime390394715061868919609715732052514009 : Nat.Prime 390394715061868919609715732052514009 := by
  refine fastPratt 390394715061868919609715732052514009 3 119 [2, 2, 2, 17, 2870549375454918526542027441562603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime2870549375454918526542027441562603

public theorem primeLeaf : Nat.Prime 390394715061868919609715732052514009 := ecPrime390394715061868919609715732052514009

end TailCertificate.DNew.P0736F2

public theorem TailCertificate.DNew.prime_390394715061868919609715732052514009 : Nat.Prime 390394715061868919609715732052514009 := TailCertificate.DNew.P0736F2.primeLeaf

#print axioms TailCertificate.DNew.prime_390394715061868919609715732052514009


namespace TailCertificate.DNew.P0736F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime264403 : Nat.Prime 264403 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime1459 : Nat.Prime 1459 := by norm_num

private theorem ecPrime282220207 : Nat.Prime 282220207 := by
  refine fastPratt 282220207 3 29 [2, 3, 103, 313, 1459] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime103 | exact ecPrime313 | exact ecPrime1459

private theorem ecPrime39483486156630339413833 : Nat.Prime 39483486156630339413833 := by
  refine blsCheck 39483486156630339413833 26152746839105550864041 74506134648 8393100223 7 8393100222 37 [2, 2, 2, 3, 11, 282220207] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime282220207

private theorem ecPrime74976863830530140181280301872219 : Nat.Prime 74976863830530140181280301872219 := by
  refine fastPratt 74976863830530140181280301872219 3 106 [2, 3, 3, 3, 7, 19, 264403, 39483486156630339413833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime264403 | exact ecPrime39483486156630339413833

private theorem ecPrime532185779469102935006727582689010463 : Nat.Prime 532185779469102935006727582689010463 := by
  refine fastPratt 532185779469102935006727582689010463 6 119 [2, 3, 7, 13, 13, 74976863830530140181280301872219] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime74976863830530140181280301872219

public theorem primeLeaf : Nat.Prime 532185779469102935006727582689010463 := ecPrime532185779469102935006727582689010463

end TailCertificate.DNew.P0736F3

public theorem TailCertificate.DNew.prime_532185779469102935006727582689010463 : Nat.Prime 532185779469102935006727582689010463 := TailCertificate.DNew.P0736F3.primeLeaf

#print axioms TailCertificate.DNew.prime_532185779469102935006727582689010463

