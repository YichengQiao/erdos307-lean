module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1206F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1381 : Nat.Prime 1381 := by norm_num

private theorem ecPrime8123 : Nat.Prime 8123 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime907 : Nat.Prime 907 := by norm_num

private theorem ecPrime2221 : Nat.Prime 2221 := by norm_num

private theorem ecPrime624478571 : Nat.Prime 624478571 := by
  refine fastPratt 624478571 2 30 [2, 5, 31, 907, 2221] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime907 | exact ecPrime2221

private theorem ecPrime28021260223655093 : Nat.Prime 28021260223655093 := by
  refine fastPratt 28021260223655093 2 55 [2, 2, 1381, 8123, 624478571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1381 | exact ecPrime8123 | exact ecPrime624478571

public theorem primeLeaf : Nat.Prime 28021260223655093 := ecPrime28021260223655093

end TailCertificate.DNew.P1206F0

public theorem TailCertificate.DNew.prime_28021260223655093 : Nat.Prime 28021260223655093 := TailCertificate.DNew.P1206F0.primeLeaf

#print axioms TailCertificate.DNew.prime_28021260223655093


namespace TailCertificate.DNew.P1206F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime3823 : Nat.Prime 3823 := by norm_num

private theorem ecPrime2561411 : Nat.Prime 2561411 := by
  refine fastPratt 2561411 2 22 [2, 5, 67, 3823] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime67 | exact ecPrime3823

private theorem ecPrime307 : Nat.Prime 307 := by norm_num

private theorem ecPrime156941 : Nat.Prime 156941 := by norm_num

private theorem ecPrime963617741 : Nat.Prime 963617741 := by
  refine fastPratt 963617741 2 30 [2, 2, 5, 307, 156941] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime307 | exact ecPrime156941

private theorem ecPrime54300863795036123 : Nat.Prime 54300863795036123 := by
  refine fastPratt 54300863795036123 2 56 [2, 11, 2561411, 963617741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime2561411 | exact ecPrime963617741

public theorem primeLeaf : Nat.Prime 54300863795036123 := ecPrime54300863795036123

end TailCertificate.DNew.P1206F1

public theorem TailCertificate.DNew.prime_54300863795036123 : Nat.Prime 54300863795036123 := TailCertificate.DNew.P1206F1.primeLeaf

#print axioms TailCertificate.DNew.prime_54300863795036123


namespace TailCertificate.DNew.P1206F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime9613 : Nat.Prime 9613 := by norm_num

private theorem ecPrime1076657 : Nat.Prime 1076657 := by
  refine fastPratt 1076657 5 21 [2, 2, 2, 2, 7, 9613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime9613

private theorem ecPrime19349782826767223801 : Nat.Prime 19349782826767223801 := by
  refine partialOrder 19349782826767223801 12794862523737469493 1423986548200 41 [2, 2, 2, 5, 5, 17, 389, 1076657] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime389 | exact ecPrime1076657

public theorem primeLeaf : Nat.Prime 19349782826767223801 := ecPrime19349782826767223801

end TailCertificate.DNew.P1206F2

public theorem TailCertificate.DNew.prime_19349782826767223801 : Nat.Prime 19349782826767223801 := TailCertificate.DNew.P1206F2.primeLeaf

#print axioms TailCertificate.DNew.prime_19349782826767223801


namespace TailCertificate.DNew.P1206F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime1733 : Nat.Prime 1733 := by norm_num

private theorem ecPrime138241 : Nat.Prime 138241 := by norm_num

private theorem ecPrime18773132333611936109 : Nat.Prime 18773132333611936109 := by
  refine partialOrder 18773132333611936109 3213671665902547201 22040592076 35 [2, 2, 23, 1733, 138241] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime1733 | exact ecPrime138241

private theorem ecPrime172938095057233155436109 : Nat.Prime 172938095057233155436109 := by
  refine fastPratt 172938095057233155436109 2 78 [2, 2, 7, 7, 47, 18773132333611936109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime47 | exact ecPrime18773132333611936109

public theorem primeLeaf : Nat.Prime 172938095057233155436109 := ecPrime172938095057233155436109

end TailCertificate.DNew.P1206F3

public theorem TailCertificate.DNew.prime_172938095057233155436109 : Nat.Prime 172938095057233155436109 := TailCertificate.DNew.P1206F3.primeLeaf

#print axioms TailCertificate.DNew.prime_172938095057233155436109


namespace TailCertificate.DNew.P1206F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime907 : Nat.Prime 907 := by norm_num

private theorem ecPrime24712123 : Nat.Prime 24712123 := by
  refine fastPratt 24712123 2 25 [2, 3, 19, 239, 907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime239 | exact ecPrime907

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime491 : Nat.Prime 491 := by norm_num

private theorem ecPrime33199 : Nat.Prime 33199 := by norm_num

private theorem ecPrime139547 : Nat.Prime 139547 := by norm_num

private theorem ecPrime55593850237 : Nat.Prime 55593850237 := by
  refine fastPratt 55593850237 2 36 [2, 2, 3, 33199, 139547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime33199 | exact ecPrime139547

private theorem ecPrime7438358885249424235650469919 : Nat.Prime 7438358885249424235650469919 := by
  refine partialOrder 7438358885249424235650469919 3250586425109996547823383274 8898685232035642 53 [2, 163, 491, 55593850237] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime163 | exact ecPrime491 | exact ecPrime55593850237

private theorem ecPrime115805113004968794156062500517060663311 : Nat.Prime 115805113004968794156062500517060663311 := by
  refine fastPratt 115805113004968794156062500517060663311 3 127 [2, 3, 3, 5, 7, 24712123, 7438358885249424235650469919] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime24712123 | exact ecPrime7438358885249424235650469919

public theorem primeLeaf : Nat.Prime 115805113004968794156062500517060663311 := ecPrime115805113004968794156062500517060663311

end TailCertificate.DNew.P1206F4

public theorem TailCertificate.DNew.prime_115805113004968794156062500517060663311 : Nat.Prime 115805113004968794156062500517060663311 := TailCertificate.DNew.P1206F4.primeLeaf

#print axioms TailCertificate.DNew.prime_115805113004968794156062500517060663311

