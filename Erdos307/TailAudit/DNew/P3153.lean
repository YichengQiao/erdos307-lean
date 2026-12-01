module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3153F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime60943 : Nat.Prime 60943 := by norm_num

public theorem primeLeaf : Nat.Prime 60943 := ecPrime60943

end TailCertificate.DNew.P3153F0

public theorem TailCertificate.DNew.prime_60943 : Nat.Prime 60943 := TailCertificate.DNew.P3153F0.primeLeaf

#print axioms TailCertificate.DNew.prime_60943


namespace TailCertificate.DNew.P3153F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime362347 : Nat.Prime 362347 := by norm_num

private theorem ecPrime10870411 : Nat.Prime 10870411 := by
  refine fastPratt 10870411 10 24 [2, 3, 5, 362347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime362347

public theorem primeLeaf : Nat.Prime 10870411 := ecPrime10870411

end TailCertificate.DNew.P3153F1

public theorem TailCertificate.DNew.prime_10870411 : Nat.Prime 10870411 := TailCertificate.DNew.P3153F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10870411


namespace TailCertificate.DNew.P3153F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime653 : Nat.Prime 653 := by norm_num

private theorem ecPrime35267 : Nat.Prime 35267 := by norm_num

private theorem ecPrime67499 : Nat.Prime 67499 := by norm_num

private theorem ecPrime279852218696405673723855067143471857729 : Nat.Prime 279852218696405673723855067143471857729 := by
  refine blsCheck 279852218696405673723855067143471857729 108559832572326057061338730785110511049 13032577239841216 674265768130391 1647662 674265768130390 54 [2, 2, 2, 2, 2, 2, 131, 653, 35267, 67499] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime131 | exact ecPrime653 | exact ecPrime35267 | exact ecPrime67499

public theorem primeLeaf : Nat.Prime 279852218696405673723855067143471857729 := ecPrime279852218696405673723855067143471857729

end TailCertificate.DNew.P3153F2

public theorem TailCertificate.DNew.prime_279852218696405673723855067143471857729 : Nat.Prime 279852218696405673723855067143471857729 := TailCertificate.DNew.P3153F2.primeLeaf

#print axioms TailCertificate.DNew.prime_279852218696405673723855067143471857729


namespace TailCertificate.DNew.P3153F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime883 : Nat.Prime 883 := by norm_num

private theorem ecPrime1493 : Nat.Prime 1493 := by norm_num

private theorem ecPrime9623 : Nat.Prime 9623 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime1451 : Nat.Prime 1451 := by norm_num

private theorem ecPrime2713 : Nat.Prime 2713 := by norm_num

private theorem ecPrime79809878263 : Nat.Prime 79809878263 := by
  refine fastPratt 79809878263 3 37 [2, 3, 31, 109, 1451, 2713] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime109 | exact ecPrime1451 | exact ecPrime2713

private theorem ecPrime319239513053 : Nat.Prime 319239513053 := by
  refine fastPratt 319239513053 2 39 [2, 2, 79809878263] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime79809878263

private theorem ecPrime64916332342123009430091605237176297940929389794169411018719 : Nat.Prime 64916332342123009430091605237176297940929389794169411018719 := by
  refine blsCheck 64916332342123009430091605237176297940929389794169411018719 14644992900859362565569233779425122194491184106368589553143 56699035661810749466854 35634387322971688692811 20193082984839 35634387322971688692810 76 [2, 7, 883, 1493, 9623, 319239513053] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime883 | exact ecPrime1493 | exact ecPrime9623 | exact ecPrime319239513053

public theorem primeLeaf : Nat.Prime 64916332342123009430091605237176297940929389794169411018719 := ecPrime64916332342123009430091605237176297940929389794169411018719

end TailCertificate.DNew.P3153F3

public theorem TailCertificate.DNew.prime_64916332342123009430091605237176297940929389794169411018719 : Nat.Prime 64916332342123009430091605237176297940929389794169411018719 := TailCertificate.DNew.P3153F3.primeLeaf

#print axioms TailCertificate.DNew.prime_64916332342123009430091605237176297940929389794169411018719

