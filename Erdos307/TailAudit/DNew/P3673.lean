module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3673F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime937 : Nat.Prime 937 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime3391 : Nat.Prime 3391 := by norm_num

private theorem ecPrime17719087249 : Nat.Prime 17719087249 := by
  refine fastPratt 17719087249 7 35 [2, 2, 2, 2, 3, 3, 131, 277, 3391] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime131 | exact ecPrime277 | exact ecPrime3391

private theorem ecPrime70876348997 : Nat.Prime 70876348997 := by
  refine fastPratt 70876348997 2 37 [2, 2, 17719087249] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17719087249

private theorem ecPrime3997153634745255533 : Nat.Prime 3997153634745255533 := by
  refine fastPratt 3997153634745255533 2 62 [2, 2, 41, 367, 937, 70876348997] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime367 | exact ecPrime937 | exact ecPrime70876348997

public theorem primeLeaf : Nat.Prime 3997153634745255533 := ecPrime3997153634745255533

end TailCertificate.DNew.P3673F0

public theorem TailCertificate.DNew.prime_3997153634745255533 : Nat.Prime 3997153634745255533 := TailCertificate.DNew.P3673F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3997153634745255533


namespace TailCertificate.DNew.P3673F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime839887 : Nat.Prime 839887 := by norm_num

private theorem ecPrime2897610151 : Nat.Prime 2897610151 := by
  refine fastPratt 2897610151 3 32 [2, 3, 5, 5, 23, 839887] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime839887

private theorem ecPrime32885373887213612600389487 : Nat.Prime 32885373887213612600389487 := by
  refine blsCheck 32885373887213612600389487 24083707414752853013217123 214423151174 54159913179 715 54159913178 38 [2, 37, 2897610151] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime2897610151

public theorem primeLeaf : Nat.Prime 32885373887213612600389487 := ecPrime32885373887213612600389487

end TailCertificate.DNew.P3673F1

public theorem TailCertificate.DNew.prime_32885373887213612600389487 : Nat.Prime 32885373887213612600389487 := TailCertificate.DNew.P3673F1.primeLeaf

#print axioms TailCertificate.DNew.prime_32885373887213612600389487


namespace TailCertificate.DNew.P3673F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime5581 : Nat.Prime 5581 := by norm_num

private theorem ecPrime52057 : Nat.Prime 52057 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime641 : Nat.Prime 641 := by norm_num

private theorem ecPrime38813833 : Nat.Prime 38813833 := by
  refine fastPratt 38813833 5 26 [2, 2, 2, 3, 3, 29, 29, 641] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime641

private theorem ecPrime19795054831 : Nat.Prime 19795054831 := by
  refine fastPratt 19795054831 3 35 [2, 3, 5, 17, 38813833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime38813833

private theorem ecPrime239782918545449614757657751800224905022908876820679838943565705959 : Nat.Prime 239782918545449614757657751800224905022908876820679838943565705959 := by
  refine blsCheck 239782918545449614757657751800224905022908876820679838943565705959 94395629784024520980594051798831162181764042481301190961315421637 13077909521467376046198 7684469890472498685709 1401979247581276053194 7684469890472498685708 74 [2, 3, 379, 5581, 52057, 19795054831] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime379 | exact ecPrime5581 | exact ecPrime52057 | exact ecPrime19795054831

public theorem primeLeaf : Nat.Prime 239782918545449614757657751800224905022908876820679838943565705959 := ecPrime239782918545449614757657751800224905022908876820679838943565705959

end TailCertificate.DNew.P3673F2

public theorem TailCertificate.DNew.prime_239782918545449614757657751800224905022908876820679838943565705959 : Nat.Prime 239782918545449614757657751800224905022908876820679838943565705959 := TailCertificate.DNew.P3673F2.primeLeaf

#print axioms TailCertificate.DNew.prime_239782918545449614757657751800224905022908876820679838943565705959

