module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0537F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime687707 : Nat.Prime 687707 := by norm_num

public theorem primeLeaf : Nat.Prime 687707 := ecPrime687707

end TailCertificate.DNew.P0537F0

public theorem TailCertificate.DNew.prime_687707 : Nat.Prime 687707 := TailCertificate.DNew.P0537F0.primeLeaf

#print axioms TailCertificate.DNew.prime_687707


namespace TailCertificate.DNew.P0537F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime80963 : Nat.Prime 80963 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime965453 : Nat.Prime 965453 := by norm_num

private theorem ecPrime23443129747 : Nat.Prime 23443129747 := by
  refine fastPratt 23443129747 3 35 [2, 3, 3, 19, 71, 965453] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime71 | exact ecPrime965453

private theorem ecPrime822661587693373627960508257 : Nat.Prime 822661587693373627960508257 := by
  refine partialOrder 822661587693373627960508257 137170657643398354442513847 6573828671134752 53 [2, 2, 2, 2, 2, 3, 23, 127, 23443129747] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime127 | exact ecPrime23443129747

private theorem ecPrime64074154419690701897025098071054343 : Nat.Prime 64074154419690701897025098071054343 := by
  refine fastPratt 64074154419690701897025098071054343 5 116 [2, 13, 37, 80963, 822661587693373627960508257] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime37 | exact ecPrime80963 | exact ecPrime822661587693373627960508257

public theorem primeLeaf : Nat.Prime 64074154419690701897025098071054343 := ecPrime64074154419690701897025098071054343

end TailCertificate.DNew.P0537F1

public theorem TailCertificate.DNew.prime_64074154419690701897025098071054343 : Nat.Prime 64074154419690701897025098071054343 := TailCertificate.DNew.P0537F1.primeLeaf

#print axioms TailCertificate.DNew.prime_64074154419690701897025098071054343


namespace TailCertificate.DNew.P0537F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime5857 : Nat.Prime 5857 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime283 : Nat.Prime 283 := by norm_num

private theorem ecPrime617 : Nat.Prime 617 := by norm_num

private theorem ecPrime25493207 : Nat.Prime 25493207 := by
  refine fastPratt 25493207 5 25 [2, 73, 283, 617] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime283 | exact ecPrime617

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime2011 : Nat.Prime 2011 := by norm_num

private theorem ecPrime48397 : Nat.Prime 48397 := by norm_num

private theorem ecPrime303931 : Nat.Prime 303931 := by norm_num

private theorem ecPrime3647173 : Nat.Prime 3647173 := by
  refine fastPratt 3647173 2 22 [2, 2, 3, 303931] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime303931

private theorem ecPrime20462375680148164187 : Nat.Prime 20462375680148164187 := by
  refine fastPratt 20462375680148164187 2 65 [2, 19, 37, 41, 2011, 48397, 3647173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime37 | exact ecPrime41 | exact ecPrime2011 | exact ecPrime48397 | exact ecPrime3647173

private theorem ecPrime1104968286728000866099 : Nat.Prime 1104968286728000866099 := by
  refine fastPratt 1104968286728000866099 2 70 [2, 3, 3, 3, 20462375680148164187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime20462375680148164187

private theorem ecPrime9231896424470864050216715465332815921508773605832449 : Nat.Prime 9231896424470864050216715465332815921508773605832449 := by
  refine partialOrder 9231896424470864050216715465332815921508773605832449 8279917013911558574285218964107917010834376239375339 2882181599608729811118774016 92 [2, 2, 2, 2, 2, 2, 2, 2, 23, 443, 1104968286728000866099] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime443 | exact ecPrime1104968286728000866099

private theorem ecPrime1997669964626715882050033303821746154510611830155754353165928596175617 : Nat.Prime 1997669964626715882050033303821746154510611830155754353165928596175617 := by
  refine fastPratt 1997669964626715882050033303821746154510611830155754353165928596175617 10 231 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 37, 5857, 25493207, 9231896424470864050216715465332815921508773605832449] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime37 | exact ecPrime5857 | exact ecPrime25493207 | exact ecPrime9231896424470864050216715465332815921508773605832449

public theorem primeLeaf : Nat.Prime 1997669964626715882050033303821746154510611830155754353165928596175617 := ecPrime1997669964626715882050033303821746154510611830155754353165928596175617

end TailCertificate.DNew.P0537F2

public theorem TailCertificate.DNew.prime_1997669964626715882050033303821746154510611830155754353165928596175617 : Nat.Prime 1997669964626715882050033303821746154510611830155754353165928596175617 := TailCertificate.DNew.P0537F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1997669964626715882050033303821746154510611830155754353165928596175617

