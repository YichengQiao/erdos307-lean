module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1148F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime1307 : Nat.Prime 1307 := by norm_num

private theorem ecPrime2053 : Nat.Prime 2053 := by norm_num

private theorem ecPrime9720632186281 : Nat.Prime 9720632186281 := by
  refine fastPratt 9720632186281 34 44 [2, 2, 2, 3, 3, 5, 29, 347, 1307, 2053] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime347 | exact ecPrime1307 | exact ecPrime2053

public theorem primeLeaf : Nat.Prime 9720632186281 := ecPrime9720632186281

end TailCertificate.DNew.P1148F0

public theorem TailCertificate.DNew.prime_9720632186281 : Nat.Prime 9720632186281 := TailCertificate.DNew.P1148F0.primeLeaf

#print axioms TailCertificate.DNew.prime_9720632186281


namespace TailCertificate.DNew.P1148F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime4919 : Nat.Prime 4919 := by norm_num

private theorem ecPrime16673 : Nat.Prime 16673 := by norm_num

private theorem ecPrime1312231793 : Nat.Prime 1312231793 := by
  refine fastPratt 1312231793 3 31 [2, 2, 2, 2, 4919, 16673] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4919 | exact ecPrime16673

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime281 : Nat.Prime 281 := by norm_num

private theorem ecPrime617 : Nat.Prime 617 := by norm_num

private theorem ecPrime1773646711 : Nat.Prime 1773646711 := by
  refine fastPratt 1773646711 3 31 [2, 3, 5, 11, 31, 281, 617] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime31 | exact ecPrime281 | exact ecPrime617

private theorem ecPrime12431356649141003547628766130580078380739344407 : Nat.Prime 12431356649141003547628766130580078380739344407 := by
  refine blsCheck 12431356649141003547628766130580078380739344407 6188053000207547123447740072920969616441113569 6344589455751849775498 5229891999293282198663 308 5229891999293282198662 73 [2, 29, 47, 1312231793, 1773646711] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime47 | exact ecPrime1312231793 | exact ecPrime1773646711

public theorem primeLeaf : Nat.Prime 12431356649141003547628766130580078380739344407 := ecPrime12431356649141003547628766130580078380739344407

end TailCertificate.DNew.P1148F1

public theorem TailCertificate.DNew.prime_12431356649141003547628766130580078380739344407 : Nat.Prime 12431356649141003547628766130580078380739344407 := TailCertificate.DNew.P1148F1.primeLeaf

#print axioms TailCertificate.DNew.prime_12431356649141003547628766130580078380739344407


namespace TailCertificate.DNew.P1148F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime593627 : Nat.Prime 593627 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime42787 : Nat.Prime 42787 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime1063 : Nat.Prime 1063 := by norm_num

private theorem ecPrime2399 : Nat.Prime 2399 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime4045009 : Nat.Prime 4045009 := by
  refine fastPratt 4045009 7 22 [2, 2, 2, 2, 3, 11, 47, 163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime47 | exact ecPrime163

private theorem ecPrime258880577 : Nat.Prime 258880577 := by
  refine fastPratt 258880577 3 28 [2, 2, 2, 2, 2, 2, 4045009] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4045009

private theorem ecPrime3982559448751269083650160064492037297037 : Nat.Prime 3982559448751269083650160064492037297037 := by
  refine blsCheck 3982559448751269083650160064492037297037 1786262144830189191652555339747212573256 81862436310642076 40325017748966029 594282 40325017748966028 57 [2, 2, 31, 1063, 2399, 258880577] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime1063 | exact ecPrime2399 | exact ecPrime258880577

private theorem ecPrime5112053134011616508464181960382623994849663571 : Nat.Prime 5112053134011616508464181960382623994849663571 := by
  refine fastPratt 5112053134011616508464181960382623994849663571 12 152 [2, 3, 5, 42787, 3982559448751269083650160064492037297037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime42787 | exact ecPrime3982559448751269083650160064492037297037

private theorem ecPrime4503424704423328187635979345780547006338881915206433229 : Nat.Prime 4503424704423328187635979345780547006338881915206433229 := by
  refine fastPratt 4503424704423328187635979345780547006338881915206433229 2 182 [2, 2, 7, 53, 593627, 5112053134011616508464181960382623994849663571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime53 | exact ecPrime593627 | exact ecPrime5112053134011616508464181960382623994849663571

public theorem primeLeaf : Nat.Prime 4503424704423328187635979345780547006338881915206433229 := ecPrime4503424704423328187635979345780547006338881915206433229

end TailCertificate.DNew.P1148F2

public theorem TailCertificate.DNew.prime_4503424704423328187635979345780547006338881915206433229 : Nat.Prime 4503424704423328187635979345780547006338881915206433229 := TailCertificate.DNew.P1148F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4503424704423328187635979345780547006338881915206433229

