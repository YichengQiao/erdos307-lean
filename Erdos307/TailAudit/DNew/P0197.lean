module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0197F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime531547 : Nat.Prime 531547 := by norm_num

private theorem ecPrime38523237607828270237 : Nat.Prime 38523237607828270237 := by
  refine blsCheck 38523237607828270237 7374781318250308904 567692196 304003667 119 304003666 30 [2, 2, 3, 89, 531547] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime89 | exact ecPrime531547

public theorem primeLeaf : Nat.Prime 38523237607828270237 := ecPrime38523237607828270237

end TailCertificate.DNew.P0197F0

public theorem TailCertificate.DNew.prime_38523237607828270237 : Nat.Prime 38523237607828270237 := TailCertificate.DNew.P0197F0.primeLeaf

#print axioms TailCertificate.DNew.prime_38523237607828270237


namespace TailCertificate.DNew.P0197F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5689 : Nat.Prime 5689 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime2100353 : Nat.Prime 2100353 := by
  refine fastPratt 2100353 3 22 [2, 2, 2, 2, 2, 2, 2, 61, 269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime269

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1543 : Nat.Prime 1543 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime34303 : Nat.Prime 34303 := by norm_num

private theorem ecPrime196762009 : Nat.Prime 196762009 := by
  refine fastPratt 196762009 7 28 [2, 2, 2, 3, 239, 34303] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime239 | exact ecPrime34303

private theorem ecPrime1821622679323 : Nat.Prime 1821622679323 := by
  refine fastPratt 1821622679323 2 41 [2, 3, 1543, 196762009] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1543 | exact ecPrime196762009

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime85103 : Nat.Prime 85103 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime263401 : Nat.Prime 263401 := by norm_num

private theorem ecPrime6076134269 : Nat.Prime 6076134269 := by
  refine fastPratt 6076134269 2 33 [2, 2, 73, 79, 263401] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime79 | exact ecPrime263401

private theorem ecPrime7172138922615586091 : Nat.Prime 7172138922615586091 := by
  refine fastPratt 7172138922615586091 2 63 [2, 5, 19, 73, 85103, 6076134269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime73 | exact ecPrime85103 | exact ecPrime6076134269

private theorem ecPrime17011 : Nat.Prime 17011 := by norm_num

private theorem ecPrime577 : Nat.Prime 577 := by norm_num

private theorem ecPrime92369 : Nat.Prime 92369 := by norm_num

private theorem ecPrime14176978859 : Nat.Prime 14176978859 := by
  refine fastPratt 14176978859 2 34 [2, 7, 19, 577, 92369] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime577 | exact ecPrime92369

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime32251 : Nat.Prime 32251 := by norm_num

private theorem ecPrime73361 : Nat.Prime 73361 := by norm_num

private theorem ecPrime1178250874279 : Nat.Prime 1178250874279 := by
  refine fastPratt 1178250874279 15 41 [2, 3, 83, 32251, 73361] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime83 | exact ecPrime32251 | exact ecPrime73361

private theorem ecPrime1798236260966109055874145397103602812622511176819 : Nat.Prime 1798236260966109055874145397103602812622511176819 := by
  refine partialOrder 1798236260966109055874145397103602812622511176819 710004909999422159316405344202386187065805029721 1704914315486194895392687626 91 [2, 3, 17011, 14176978859, 1178250874279] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17011 | exact ecPrime14176978859 | exact ecPrime1178250874279

private theorem ecPrime17333837175424559076825503472513433125628923681518841243152395424966977 : Nat.Prime 17333837175424559076825503472513433125628923681518841243152395424966977 := by
  refine fastPratt 17333837175424559076825503472513433125628923681518841243152395424966977 23 234 [2, 2, 2, 2, 2, 2, 3, 7, 7172138922615586091, 1798236260966109055874145397103602812622511176819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime7172138922615586091 | exact ecPrime1798236260966109055874145397103602812622511176819

private theorem ecPrime16600991952645326315386332946104620265670899302130670855976601889144359660343027543385018411909 : Nat.Prime 16600991952645326315386332946104620265670899302130670855976601889144359660343027543385018411909 := by
  refine fastPratt 16600991952645326315386332946104620265670899302130670855976601889144359660343027543385018411909 2 313 [2, 2, 11, 5689, 2100353, 1821622679323, 17333837175424559076825503472513433125628923681518841243152395424966977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime5689 | exact ecPrime2100353 | exact ecPrime1821622679323 | exact ecPrime17333837175424559076825503472513433125628923681518841243152395424966977

public theorem primeLeaf : Nat.Prime 16600991952645326315386332946104620265670899302130670855976601889144359660343027543385018411909 := ecPrime16600991952645326315386332946104620265670899302130670855976601889144359660343027543385018411909

end TailCertificate.DNew.P0197F1

public theorem TailCertificate.DNew.prime_16600991952645326315386332946104620265670899302130670855976601889144359660343027543385018411909 : Nat.Prime 16600991952645326315386332946104620265670899302130670855976601889144359660343027543385018411909 := TailCertificate.DNew.P0197F1.primeLeaf

#print axioms TailCertificate.DNew.prime_16600991952645326315386332946104620265670899302130670855976601889144359660343027543385018411909

