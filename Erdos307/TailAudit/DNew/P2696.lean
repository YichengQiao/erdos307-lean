module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2696F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime5719913 : Nat.Prime 5719913 := by
  refine fastPratt 5719913 3 23 [2, 2, 2, 11, 11, 19, 311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime311

public theorem primeLeaf : Nat.Prime 5719913 := ecPrime5719913

end TailCertificate.DNew.P2696F0

public theorem TailCertificate.DNew.prime_5719913 : Nat.Prime 5719913 := TailCertificate.DNew.P2696F0.primeLeaf

#print axioms TailCertificate.DNew.prime_5719913


namespace TailCertificate.DNew.P2696F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime24967 : Nat.Prime 24967 := by norm_num

private theorem ecPrime391961 : Nat.Prime 391961 := by norm_num

private theorem ecPrime1644063168217 : Nat.Prime 1644063168217 := by
  refine fastPratt 1644063168217 5 41 [2, 2, 2, 3, 7, 24967, 391961] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime24967 | exact ecPrime391961

private theorem ecPrime29593137027907 : Nat.Prime 29593137027907 := by
  refine fastPratt 29593137027907 2 45 [2, 3, 3, 1644063168217] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1644063168217

private theorem ecPrime177558822167443 : Nat.Prime 177558822167443 := by
  refine fastPratt 177558822167443 2 48 [2, 3, 29593137027907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29593137027907

public theorem primeLeaf : Nat.Prime 177558822167443 := ecPrime177558822167443

end TailCertificate.DNew.P2696F1

public theorem TailCertificate.DNew.prime_177558822167443 : Nat.Prime 177558822167443 := TailCertificate.DNew.P2696F1.primeLeaf

#print axioms TailCertificate.DNew.prime_177558822167443


namespace TailCertificate.DNew.P2696F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime571 : Nat.Prime 571 := by norm_num

private theorem ecPrime573047 : Nat.Prime 573047 := by norm_num

private theorem ecPrime3438283 : Nat.Prime 3438283 := by
  refine fastPratt 3438283 2 22 [2, 3, 573047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime573047

private theorem ecPrime20629699 : Nat.Prime 20629699 := by
  refine fastPratt 20629699 2 25 [2, 3, 3438283] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3438283

private theorem ecPrime17881369239823 : Nat.Prime 17881369239823 := by
  refine fastPratt 17881369239823 3 45 [2, 3, 11, 23, 571, 20629699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime23 | exact ecPrime571 | exact ecPrime20629699

private theorem ecPrime4993626027415331829944891230781 : Nat.Prime 4993626027415331829944891230781 := by
  refine partialOrder 4993626027415331829944891230781 4193807827254199523754267418107 23961034781362820 55 [2, 2, 5, 67, 17881369239823] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime67 | exact ecPrime17881369239823

public theorem primeLeaf : Nat.Prime 4993626027415331829944891230781 := ecPrime4993626027415331829944891230781

end TailCertificate.DNew.P2696F2

public theorem TailCertificate.DNew.prime_4993626027415331829944891230781 : Nat.Prime 4993626027415331829944891230781 := TailCertificate.DNew.P2696F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4993626027415331829944891230781


namespace TailCertificate.DNew.P2696F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime5119 : Nat.Prime 5119 := by norm_num

private theorem ecPrime49741 : Nat.Prime 49741 := by norm_num

private theorem ecPrime2477493261671 : Nat.Prime 2477493261671 := by
  refine fastPratt 2477493261671 14 42 [2, 5, 7, 139, 5119, 49741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime139 | exact ecPrime5119 | exact ecPrime49741

private theorem ecPrime4954986523343 : Nat.Prime 4954986523343 := by
  refine fastPratt 4954986523343 5 43 [2, 2477493261671] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2477493261671

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime283 : Nat.Prime 283 := by norm_num

private theorem ecPrime619 : Nat.Prime 619 := by norm_num

private theorem ecPrime1305068651 : Nat.Prime 1305068651 := by
  refine fastPratt 1305068651 6 31 [2, 5, 5, 149, 283, 619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime149 | exact ecPrime283 | exact ecPrime619

private theorem ecPrime7830411907 : Nat.Prime 7830411907 := by
  refine fastPratt 7830411907 13 33 [2, 3, 1305068651] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1305068651

private theorem ecPrime78304119071 : Nat.Prime 78304119071 := by
  refine fastPratt 78304119071 23 37 [2, 5, 7830411907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7830411907

private theorem ecPrime506471042151229 : Nat.Prime 506471042151229 := by
  refine fastPratt 506471042151229 2 49 [2, 2, 3, 7, 7, 11, 78304119071] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime78304119071

private theorem ecPrime721802951603503820079538669058857632886586123512183501 : Nat.Prime 721802951603503820079538669058857632886586123512183501 := by
  refine partialOrder 721802951603503820079538669058857632886586123512183501 457880212859978547839005185970477047607189526996929775 3764335782484236285516957820500 102 [2, 2, 3, 5, 5, 5, 4954986523343, 506471042151229] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime4954986523343 | exact ecPrime506471042151229

public theorem primeLeaf : Nat.Prime 721802951603503820079538669058857632886586123512183501 := ecPrime721802951603503820079538669058857632886586123512183501

end TailCertificate.DNew.P2696F3

public theorem TailCertificate.DNew.prime_721802951603503820079538669058857632886586123512183501 : Nat.Prime 721802951603503820079538669058857632886586123512183501 := TailCertificate.DNew.P2696F3.primeLeaf

#print axioms TailCertificate.DNew.prime_721802951603503820079538669058857632886586123512183501

