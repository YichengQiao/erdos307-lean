module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0776F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime58073 : Nat.Prime 58073 := by norm_num

public theorem primeLeaf : Nat.Prime 58073 := ecPrime58073

end TailCertificate.DNew.P0776F0

public theorem TailCertificate.DNew.prime_58073 : Nat.Prime 58073 := TailCertificate.DNew.P0776F0.primeLeaf

#print axioms TailCertificate.DNew.prime_58073


namespace TailCertificate.DNew.P0776F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1091 : Nat.Prime 1091 := by norm_num

private theorem ecPrime21121 : Nat.Prime 21121 := by norm_num

private theorem ecPrime46086023 : Nat.Prime 46086023 := by
  refine fastPratt 46086023 5 26 [2, 1091, 21121] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1091 | exact ecPrime21121

public theorem primeLeaf : Nat.Prime 46086023 := ecPrime46086023

end TailCertificate.DNew.P0776F1

public theorem TailCertificate.DNew.prime_46086023 : Nat.Prime 46086023 := TailCertificate.DNew.P0776F1.primeLeaf

#print axioms TailCertificate.DNew.prime_46086023


namespace TailCertificate.DNew.P0776F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime14071 : Nat.Prime 14071 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime55621 : Nat.Prime 55621 := by norm_num

private theorem ecPrime5339617 : Nat.Prime 5339617 := by
  refine fastPratt 5339617 11 23 [2, 2, 2, 2, 2, 3, 55621] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime55621

private theorem ecPrime138723249661 : Nat.Prime 138723249661 := by
  refine fastPratt 138723249661 2 38 [2, 2, 3, 5, 433, 5339617] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime433 | exact ecPrime5339617

private theorem ecPrime60858281231891044795449108505608374101 : Nat.Prime 60858281231891044795449108505608374101 := by
  refine partialOrder 60858281231891044795449108505608374101 17208363260861115324217827616584805145 11126256622085606700 64 [2, 2, 3, 5, 5, 19, 14071, 138723249661] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime14071 | exact ecPrime138723249661

public theorem primeLeaf : Nat.Prime 60858281231891044795449108505608374101 := ecPrime60858281231891044795449108505608374101

end TailCertificate.DNew.P0776F2

public theorem TailCertificate.DNew.prime_60858281231891044795449108505608374101 : Nat.Prime 60858281231891044795449108505608374101 := TailCertificate.DNew.P0776F2.primeLeaf

#print axioms TailCertificate.DNew.prime_60858281231891044795449108505608374101


namespace TailCertificate.DNew.P0776F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime3389 : Nat.Prime 3389 := by norm_num

private theorem ecPrime607307 : Nat.Prime 607307 := by norm_num

private theorem ecPrime24697961077 : Nat.Prime 24697961077 := by
  refine fastPratt 24697961077 2 35 [2, 2, 3, 3389, 607307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3389 | exact ecPrime607307

private theorem ecPrime797 : Nat.Prime 797 := by norm_num

private theorem ecPrime1823 : Nat.Prime 1823 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime1033 : Nat.Prime 1033 := by norm_num

private theorem ecPrime187433 : Nat.Prime 187433 := by norm_num

private theorem ecPrime13417823723967446346499624111793204037011 : Nat.Prime 13417823723967446346499624111793204037011 := by
  refine blsCheck 13417823723967446346499624111793204037011 4327095461589694103379321895993422375627 404509265561690 177593969229819 82002130189 177593969229818 49 [2, 5, 401, 521, 1033, 187433] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime401 | exact ecPrime521 | exact ecPrime1033 | exact ecPrime187433

private theorem ecPrime1403652386958317696711955265946770444898286905353 : Nat.Prime 1403652386958317696711955265946770444898286905353 := by
  refine fastPratt 1403652386958317696711955265946770444898286905353 7 160 [2, 2, 2, 3, 3, 797, 1823, 13417823723967446346499624111793204037011] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime797 | exact ecPrime1823 | exact ecPrime13417823723967446346499624111793204037011

private theorem ecPrime762681744412162803685427564856207440042940990672517892793983 : Nat.Prime 762681744412162803685427564856207440042940990672517892793983 := by
  refine fastPratt 762681744412162803685427564856207440042940990672517892793983 5 199 [2, 11, 24697961077, 1403652386958317696711955265946770444898286905353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime24697961077 | exact ecPrime1403652386958317696711955265946770444898286905353

public theorem primeLeaf : Nat.Prime 762681744412162803685427564856207440042940990672517892793983 := ecPrime762681744412162803685427564856207440042940990672517892793983

end TailCertificate.DNew.P0776F3

public theorem TailCertificate.DNew.prime_762681744412162803685427564856207440042940990672517892793983 : Nat.Prime 762681744412162803685427564856207440042940990672517892793983 := TailCertificate.DNew.P0776F3.primeLeaf

#print axioms TailCertificate.DNew.prime_762681744412162803685427564856207440042940990672517892793983

