module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0203F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime863 : Nat.Prime 863 := by norm_num

private theorem ecPrime258871 : Nat.Prime 258871 := by norm_num

private theorem ecPrime446811347 : Nat.Prime 446811347 := by
  refine fastPratt 446811347 2 29 [2, 863, 258871] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime863 | exact ecPrime258871

public theorem primeLeaf : Nat.Prime 446811347 := ecPrime446811347

end TailCertificate.DNew.P0203F0

public theorem TailCertificate.DNew.prime_446811347 : Nat.Prime 446811347 := TailCertificate.DNew.P0203F0.primeLeaf

#print axioms TailCertificate.DNew.prime_446811347


namespace TailCertificate.DNew.P0203F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime4789 : Nat.Prime 4789 := by norm_num

private theorem ecPrime55791851 : Nat.Prime 55791851 := by
  refine fastPratt 55791851 10 26 [2, 5, 5, 233, 4789] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime233 | exact ecPrime4789

private theorem ecPrime669502213 : Nat.Prime 669502213 := by
  refine fastPratt 669502213 2 30 [2, 2, 3, 55791851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime55791851

private theorem ecPrime666222910477902937696421 : Nat.Prime 666222910477902937696421 := by
  refine blsCheck 666222910477902937696421 559507723533044951350360 174070575380 171832838129 21 171832838128 38 [2, 2, 5, 13, 669502213] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime669502213

public theorem primeLeaf : Nat.Prime 666222910477902937696421 := ecPrime666222910477902937696421

end TailCertificate.DNew.P0203F1

public theorem TailCertificate.DNew.prime_666222910477902937696421 : Nat.Prime 666222910477902937696421 := TailCertificate.DNew.P0203F1.primeLeaf

#print axioms TailCertificate.DNew.prime_666222910477902937696421


namespace TailCertificate.DNew.P0203F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime14081 : Nat.Prime 14081 := by norm_num

private theorem ecPrime65111 : Nat.Prime 65111 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime4339 : Nat.Prime 4339 := by norm_num

private theorem ecPrime8291 : Nat.Prime 8291 := by norm_num

private theorem ecPrime71949299 : Nat.Prime 71949299 := by
  refine fastPratt 71949299 2 27 [2, 4339, 8291] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4339 | exact ecPrime8291

private theorem ecPrime863391589 : Nat.Prime 863391589 := by
  refine fastPratt 863391589 2 30 [2, 2, 3, 71949299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71949299

private theorem ecPrime525251033987327936512235919179 : Nat.Prime 525251033987327936512235919179 := by
  refine partialOrder 525251033987327936512235919179 145631255194794920817496004902 1583163151978335398 61 [2, 14081, 65111, 863391589] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime14081 | exact ecPrime65111 | exact ecPrime863391589

public theorem primeLeaf : Nat.Prime 525251033987327936512235919179 := ecPrime525251033987327936512235919179

end TailCertificate.DNew.P0203F2

public theorem TailCertificate.DNew.prime_525251033987327936512235919179 : Nat.Prime 525251033987327936512235919179 := TailCertificate.DNew.P0203F2.primeLeaf

#print axioms TailCertificate.DNew.prime_525251033987327936512235919179


namespace TailCertificate.DNew.P0203F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime817027 : Nat.Prime 817027 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime1187 : Nat.Prime 1187 := by norm_num

private theorem ecPrime2801 : Nat.Prime 2801 := by norm_num

private theorem ecPrime452171033 : Nat.Prime 452171033 := by
  refine fastPratt 452171033 3 29 [2, 2, 2, 17, 1187, 2801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime1187 | exact ecPrime2801

private theorem ecPrime15516309588313423 : Nat.Prime 15516309588313423 := by
  refine fastPratt 15516309588313423 3 54 [2, 3, 7, 817027, 452171033] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime817027 | exact ecPrime452171033

private theorem ecPrime4959422404222623515880409328394654984071544908851 : Nat.Prime 4959422404222623515880409328394654984071544908851 := by
  refine blsCheck 4959422404222623515880409328394654984071544908851 2553908148407069185223390529523739768588667636023 75122988687298853125650 59389454075516629897429 878 59389454075516629897428 76 [2, 3, 3, 5, 5, 7, 29, 53, 15516309588313423] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime29 | exact ecPrime53 | exact ecPrime15516309588313423

public theorem primeLeaf : Nat.Prime 4959422404222623515880409328394654984071544908851 := ecPrime4959422404222623515880409328394654984071544908851

end TailCertificate.DNew.P0203F3

public theorem TailCertificate.DNew.prime_4959422404222623515880409328394654984071544908851 : Nat.Prime 4959422404222623515880409328394654984071544908851 := TailCertificate.DNew.P0203F3.primeLeaf

#print axioms TailCertificate.DNew.prime_4959422404222623515880409328394654984071544908851

