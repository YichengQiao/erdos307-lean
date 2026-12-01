module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2361F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime761 : Nat.Prime 761 := by norm_num

private theorem ecPrime1741 : Nat.Prime 1741 := by norm_num

private theorem ecPrime360373073 : Nat.Prime 360373073 := by
  refine fastPratt 360373073 5 29 [2, 2, 2, 2, 17, 761, 1741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime761 | exact ecPrime1741

private theorem ecPrime2162238439 : Nat.Prime 2162238439 := by
  refine fastPratt 2162238439 6 32 [2, 3, 360373073] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime360373073

public theorem primeLeaf : Nat.Prime 2162238439 := ecPrime2162238439

end TailCertificate.DNew.P2361F0

public theorem TailCertificate.DNew.prime_2162238439 : Nat.Prime 2162238439 := TailCertificate.DNew.P2361F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2162238439


namespace TailCertificate.DNew.P2361F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime91381 : Nat.Prime 91381 := by norm_num

private theorem ecPrime1129144980202898523437 : Nat.Prime 1129144980202898523437 := by
  refine partialOrder 1129144980202898523437 551750740064637908941 34864044644 36 [2, 2, 11, 13, 23, 29, 91381] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime23 | exact ecPrime29 | exact ecPrime91381

public theorem primeLeaf : Nat.Prime 1129144980202898523437 := ecPrime1129144980202898523437

end TailCertificate.DNew.P2361F1

public theorem TailCertificate.DNew.prime_1129144980202898523437 : Nat.Prime 1129144980202898523437 := TailCertificate.DNew.P2361F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1129144980202898523437


namespace TailCertificate.DNew.P2361F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime57373 : Nat.Prime 57373 := by norm_num

private theorem ecPrime1262207 : Nat.Prime 1262207 := by
  refine fastPratt 1262207 7 21 [2, 11, 57373] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime57373

private theorem ecPrime370707162158651304825184015188293 : Nat.Prime 370707162158651304825184015188293 := by
  refine blsCheck 370707162158651304825184015188293 338441326373069636324699576387617 4107982431330772 3973057249613449 21 3973057249613448 52 [2, 2, 19, 41, 47, 71, 313, 1262207] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime41 | exact ecPrime47 | exact ecPrime71 | exact ecPrime313 | exact ecPrime1262207

private theorem ecPrime521214269995063734584208725354739959 : Nat.Prime 521214269995063734584208725354739959 := by
  refine fastPratt 521214269995063734584208725354739959 19 119 [2, 19, 37, 370707162158651304825184015188293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime37 | exact ecPrime370707162158651304825184015188293

public theorem primeLeaf : Nat.Prime 521214269995063734584208725354739959 := ecPrime521214269995063734584208725354739959

end TailCertificate.DNew.P2361F2

public theorem TailCertificate.DNew.prime_521214269995063734584208725354739959 : Nat.Prime 521214269995063734584208725354739959 := TailCertificate.DNew.P2361F2.primeLeaf

#print axioms TailCertificate.DNew.prime_521214269995063734584208725354739959


namespace TailCertificate.DNew.P2361F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime7253 : Nat.Prime 7253 := by norm_num

private theorem ecPrime1102457 : Nat.Prime 1102457 := by
  refine fastPratt 1102457 3 21 [2, 2, 2, 19, 7253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime7253

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime10181 : Nat.Prime 10181 := by norm_num

private theorem ecPrime16493221 : Nat.Prime 16493221 := by
  refine fastPratt 16493221 18 24 [2, 2, 3, 3, 3, 3, 5, 10181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime10181

private theorem ecPrime8873352899 : Nat.Prime 8873352899 := by
  refine fastPratt 8873352899 2 34 [2, 269, 16493221] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime269 | exact ecPrime16493221

private theorem ecPrime536601579332147096088935581864090753530623748179 : Nat.Prime 536601579332147096088935581864090753530623748179 := by
  refine blsCheck 536601579332147096088935581864090753530623748179 400568807488987226133467480792631305015988470669 19564980033945686 11973681907062631 1401822829616222 11973681907062630 55 [2, 1102457, 8873352899] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1102457 | exact ecPrime8873352899

public theorem primeLeaf : Nat.Prime 536601579332147096088935581864090753530623748179 := ecPrime536601579332147096088935581864090753530623748179

end TailCertificate.DNew.P2361F3

public theorem TailCertificate.DNew.prime_536601579332147096088935581864090753530623748179 : Nat.Prime 536601579332147096088935581864090753530623748179 := TailCertificate.DNew.P2361F3.primeLeaf

#print axioms TailCertificate.DNew.prime_536601579332147096088935581864090753530623748179

