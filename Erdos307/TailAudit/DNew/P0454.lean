module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0454F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime10337 : Nat.Prime 10337 := by norm_num

public theorem primeLeaf : Nat.Prime 10337 := ecPrime10337

end TailCertificate.DNew.P0454F0

public theorem TailCertificate.DNew.prime_10337 : Nat.Prime 10337 := TailCertificate.DNew.P0454F0.primeLeaf

#print axioms TailCertificate.DNew.prime_10337


namespace TailCertificate.DNew.P0454F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime336887 : Nat.Prime 336887 := by norm_num

public theorem primeLeaf : Nat.Prime 336887 := ecPrime336887

end TailCertificate.DNew.P0454F1

public theorem TailCertificate.DNew.prime_336887 : Nat.Prime 336887 := TailCertificate.DNew.P0454F1.primeLeaf

#print axioms TailCertificate.DNew.prime_336887


namespace TailCertificate.DNew.P0454F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1259 : Nat.Prime 1259 := by norm_num

private theorem ecPrime111977 : Nat.Prime 111977 := by norm_num

private theorem ecPrime14487688134066345621389227 : Nat.Prime 14487688134066345621389227 := by
  refine blsCheck 14487688134066345621389227 4273177084132594558522578 98967288186 16035040547 1479 16035040546 37 [2, 3, 3, 3, 13, 1259, 111977] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1259 | exact ecPrime111977

public theorem primeLeaf : Nat.Prime 14487688134066345621389227 := ecPrime14487688134066345621389227

end TailCertificate.DNew.P0454F2

public theorem TailCertificate.DNew.prime_14487688134066345621389227 : Nat.Prime 14487688134066345621389227 := TailCertificate.DNew.P0454F2.primeLeaf

#print axioms TailCertificate.DNew.prime_14487688134066345621389227


namespace TailCertificate.DNew.P0454F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime27299 : Nat.Prime 27299 := by norm_num

private theorem ecPrime5787389 : Nat.Prime 5787389 := by
  refine fastPratt 5787389 2 23 [2, 2, 53, 27299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime27299

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime11593 : Nat.Prime 11593 := by norm_num

private theorem ecPrime108211 : Nat.Prime 108211 := by norm_num

private theorem ecPrime27598782707 : Nat.Prime 27598782707 := by
  refine fastPratt 27598782707 2 35 [2, 11, 11593, 108211] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime11593 | exact ecPrime108211

private theorem ecPrime1153021943933047 : Nat.Prime 1153021943933047 := by
  refine fastPratt 1153021943933047 3 51 [2, 3, 3, 11, 211, 27598782707] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime211 | exact ecPrime27598782707

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime10709 : Nat.Prime 10709 := by norm_num

private theorem ecPrime3919578321166741 : Nat.Prime 3919578321166741 := by
  refine fastPratt 3919578321166741 2 52 [2, 2, 3, 3, 3, 5, 23, 23, 43, 83, 359, 10709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime43 | exact ecPrime83 | exact ecPrime359 | exact ecPrime10709

private theorem ecPrime719229417066125990596016529618582861994423634093341783732473368201771922601 : Nat.Prime 719229417066125990596016529618582861994423634093341783732473368201771922601 := by
  refine partialOrder 719229417066125990596016529618582861994423634093341783732473368201771922601 442606550121937401205217042829002061572539036762063604129035015899656416731 15693175969159657526657134330023415021800 134 [2, 2, 2, 3, 5, 5, 5787389, 1153021943933047, 3919578321166741] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime5787389 | exact ecPrime1153021943933047 | exact ecPrime3919578321166741

public theorem primeLeaf : Nat.Prime 719229417066125990596016529618582861994423634093341783732473368201771922601 := ecPrime719229417066125990596016529618582861994423634093341783732473368201771922601

end TailCertificate.DNew.P0454F3

public theorem TailCertificate.DNew.prime_719229417066125990596016529618582861994423634093341783732473368201771922601 : Nat.Prime 719229417066125990596016529618582861994423634093341783732473368201771922601 := TailCertificate.DNew.P0454F3.primeLeaf

#print axioms TailCertificate.DNew.prime_719229417066125990596016529618582861994423634093341783732473368201771922601

