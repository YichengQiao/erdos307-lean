module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0569F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime123031 : Nat.Prime 123031 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime1006187293 : Nat.Prime 1006187293 := by
  refine fastPratt 1006187293 2 30 [2, 2, 3, 3, 3, 11, 71, 79, 151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime71 | exact ecPrime79 | exact ecPrime151

private theorem ecPrime2971013492281993 : Nat.Prime 2971013492281993 := by
  refine fastPratt 2971013492281993 10 52 [2, 2, 2, 3, 123031, 1006187293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime123031 | exact ecPrime1006187293

public theorem primeLeaf : Nat.Prime 2971013492281993 := ecPrime2971013492281993

end TailCertificate.DNew.P0569F0

public theorem TailCertificate.DNew.prime_2971013492281993 : Nat.Prime 2971013492281993 := TailCertificate.DNew.P0569F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2971013492281993


namespace TailCertificate.DNew.P0569F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime571 : Nat.Prime 571 := by norm_num

private theorem ecPrime2683 : Nat.Prime 2683 := by norm_num

private theorem ecPrime125623427 : Nat.Prime 125623427 := by
  refine fastPratt 125623427 2 27 [2, 41, 571, 2683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime571 | exact ecPrime2683

private theorem ecPrime525742584388037 : Nat.Prime 525742584388037 := by
  refine fastPratt 525742584388037 2 49 [2, 2, 47, 113, 197, 125623427] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime113 | exact ecPrime197 | exact ecPrime125623427

private theorem ecPrime199782182067454061 : Nat.Prime 199782182067454061 := by
  refine fastPratt 199782182067454061 2 58 [2, 2, 5, 19, 525742584388037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime525742584388037

public theorem primeLeaf : Nat.Prime 199782182067454061 := ecPrime199782182067454061

end TailCertificate.DNew.P0569F1

public theorem TailCertificate.DNew.prime_199782182067454061 : Nat.Prime 199782182067454061 := TailCertificate.DNew.P0569F1.primeLeaf

#print axioms TailCertificate.DNew.prime_199782182067454061


namespace TailCertificate.DNew.P0569F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime49597 : Nat.Prime 49597 := by norm_num

private theorem ecPrime12101669 : Nat.Prime 12101669 := by
  refine fastPratt 12101669 2 24 [2, 2, 61, 49597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime49597

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime2281 : Nat.Prime 2281 := by norm_num

private theorem ecPrime11731 : Nat.Prime 11731 := by norm_num

private theorem ecPrime8553748477183068607155601 : Nat.Prime 8553748477183068607155601 := by
  refine blsCheck 8553748477183068607155601 4529443861183050038119411 32110093200 2821587233 8296 2821587232 35 [2, 2, 2, 2, 3, 5, 5, 2281, 11731] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime2281 | exact ecPrime11731

private theorem ecPrime828117062240988389504704918384553 : Nat.Prime 828117062240988389504704918384553 := by
  refine fastPratt 828117062240988389504704918384553 3 110 [2, 2, 2, 12101669, 8553748477183068607155601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime12101669 | exact ecPrime8553748477183068607155601

public theorem primeLeaf : Nat.Prime 828117062240988389504704918384553 := ecPrime828117062240988389504704918384553

end TailCertificate.DNew.P0569F2

public theorem TailCertificate.DNew.prime_828117062240988389504704918384553 : Nat.Prime 828117062240988389504704918384553 := TailCertificate.DNew.P0569F2.primeLeaf

#print axioms TailCertificate.DNew.prime_828117062240988389504704918384553


namespace TailCertificate.DNew.P0569F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime231967 : Nat.Prime 231967 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime8243 : Nat.Prime 8243 := by norm_num

private theorem ecPrime257953 : Nat.Prime 257953 := by norm_num

private theorem ecPrime1620245613199 : Nat.Prime 1620245613199 := by
  refine fastPratt 1620245613199 3 41 [2, 3, 127, 8243, 257953] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime127 | exact ecPrime8243 | exact ecPrime257953

private theorem ecPrime36416655862166340848441951962275449502715811 : Nat.Prime 36416655862166340848441951962275449502715811 := by
  refine partialOrder 36416655862166340848441951962275449502715811 13341604223140753418658976710955064496513044 30379431249304848559390 75 [2, 5, 59, 137, 231967, 1620245613199] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime59 | exact ecPrime137 | exact ecPrime231967 | exact ecPrime1620245613199

public theorem primeLeaf : Nat.Prime 36416655862166340848441951962275449502715811 := ecPrime36416655862166340848441951962275449502715811

end TailCertificate.DNew.P0569F3

public theorem TailCertificate.DNew.prime_36416655862166340848441951962275449502715811 : Nat.Prime 36416655862166340848441951962275449502715811 := TailCertificate.DNew.P0569F3.primeLeaf

#print axioms TailCertificate.DNew.prime_36416655862166340848441951962275449502715811

