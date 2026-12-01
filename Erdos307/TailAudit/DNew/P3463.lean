module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3463F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime98299 : Nat.Prime 98299 := by norm_num

private theorem ecPrime64909778671 : Nat.Prime 64909778671 := by
  refine fastPratt 64909778671 12 36 [2, 3, 3, 5, 11, 23, 29, 98299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime23 | exact ecPrime29 | exact ecPrime98299

private theorem ecPrime17473981030273858051796851337 : Nat.Prime 17473981030273858051796851337 := by
  refine blsCheck 17473981030273858051796851337 8488883748349981908333789569 16097625110408 6959675009481 67 6959675009480 44 [2, 2, 2, 31, 64909778671] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime64909778671

public theorem primeLeaf : Nat.Prime 17473981030273858051796851337 := ecPrime17473981030273858051796851337

end TailCertificate.DNew.P3463F0

public theorem TailCertificate.DNew.prime_17473981030273858051796851337 : Nat.Prime 17473981030273858051796851337 := TailCertificate.DNew.P3463F0.primeLeaf

#print axioms TailCertificate.DNew.prime_17473981030273858051796851337


namespace TailCertificate.DNew.P3463F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime12239 : Nat.Prime 12239 := by norm_num

private theorem ecPrime386874791 : Nat.Prime 386874791 := by
  refine fastPratt 386874791 7 29 [2, 5, 29, 109, 12239] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime109 | exact ecPrime12239

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime1341131089 : Nat.Prime 1341131089 := by
  refine fastPratt 1341131089 29 31 [2, 2, 2, 2, 3, 11, 11, 17, 17, 17, 47] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime17 | exact ecPrime47

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime18719 : Nat.Prime 18719 := by norm_num

private theorem ecPrime212162269141 : Nat.Prime 212162269141 := by
  refine fastPratt 212162269141 2 38 [2, 2, 3, 3, 3, 5, 139, 151, 18719] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime139 | exact ecPrime151 | exact ecPrime18719

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime7603 : Nat.Prime 7603 := by norm_num

private theorem ecPrime16678427393 : Nat.Prime 16678427393 := by
  refine fastPratt 16678427393 3 34 [2, 2, 2, 2, 2, 2, 2, 2, 11, 19, 41, 7603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime41 | exact ecPrime7603

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime118463 : Nat.Prime 118463 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime859 : Nat.Prime 859 := by norm_num

private theorem ecPrime1041109 : Nat.Prime 1041109 := by
  refine fastPratt 1041109 2 20 [2, 2, 3, 101, 859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime101 | exact ecPrime859

private theorem ecPrime986971333 : Nat.Prime 986971333 := by
  refine fastPratt 986971333 5 30 [2, 2, 3, 79, 1041109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime79 | exact ecPrime1041109

private theorem ecPrime633387913919172403990836574997018204137 : Nat.Prime 633387913919172403990836574997018204137 := by
  refine partialOrder 633387913919172403990836574997018204137 613244231288767859249197040506693686763 204133177236857009112 68 [2, 2, 2, 3, 3, 3, 59, 137, 118463, 986971333] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime137 | exact ecPrime118463 | exact ecPrime986971333

private theorem ecPrime21127828667809302021220862506833134618396413449683 : Nat.Prime 21127828667809302021220862506833134618396413449683 := by
  refine fastPratt 21127828667809302021220862506833134618396413449683 2 164 [2, 16678427393, 633387913919172403990836574997018204137] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime16678427393 | exact ecPrime633387913919172403990836574997018204137

private theorem ecPrime36069946529532764521782083533933351221637811159972683584879704336807803 : Nat.Prime 36069946529532764521782083533933351221637811159972683584879704336807803 := by
  refine fastPratt 36069946529532764521782083533933351221637811159972683584879704336807803 2 235 [2, 3, 1341131089, 212162269141, 21127828667809302021220862506833134618396413449683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1341131089 | exact ecPrime212162269141 | exact ecPrime21127828667809302021220862506833134618396413449683

private theorem ecPrime586091227049754871284699657618870279795630360548899780159597587768661120497355267 : Nat.Prime 586091227049754871284699657618870279795630360548899780159597587768661120497355267 := by
  refine fastPratt 586091227049754871284699657618870279795630360548899780159597587768661120497355267 2 269 [2, 3, 7, 386874791, 36069946529532764521782083533933351221637811159972683584879704336807803] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime386874791 | exact ecPrime36069946529532764521782083533933351221637811159972683584879704336807803

public theorem primeLeaf : Nat.Prime 586091227049754871284699657618870279795630360548899780159597587768661120497355267 := ecPrime586091227049754871284699657618870279795630360548899780159597587768661120497355267

end TailCertificate.DNew.P3463F1

public theorem TailCertificate.DNew.prime_586091227049754871284699657618870279795630360548899780159597587768661120497355267 : Nat.Prime 586091227049754871284699657618870279795630360548899780159597587768661120497355267 := TailCertificate.DNew.P3463F1.primeLeaf

#print axioms TailCertificate.DNew.prime_586091227049754871284699657618870279795630360548899780159597587768661120497355267

