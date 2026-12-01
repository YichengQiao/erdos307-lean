module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0896F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime1303 : Nat.Prime 1303 := by norm_num

private theorem ecPrime16487 : Nat.Prime 16487 := by norm_num

private theorem ecPrime12115133241073 : Nat.Prime 12115133241073 := by
  refine fastPratt 12115133241073 15 44 [2, 2, 2, 2, 3, 31, 379, 1303, 16487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime379 | exact ecPrime1303 | exact ecPrime16487

public theorem primeLeaf : Nat.Prime 12115133241073 := ecPrime12115133241073

end TailCertificate.DNew.P0896F0

public theorem TailCertificate.DNew.prime_12115133241073 : Nat.Prime 12115133241073 := TailCertificate.DNew.P0896F0.primeLeaf

#print axioms TailCertificate.DNew.prime_12115133241073


namespace TailCertificate.DNew.P0896F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1609 : Nat.Prime 1609 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime38977 : Nat.Prime 38977 := by norm_num

private theorem ecPrime2572483 : Nat.Prime 2572483 := by
  refine fastPratt 2572483 2 22 [2, 3, 11, 38977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime38977

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime1254301 : Nat.Prime 1254301 := by
  refine fastPratt 1254301 2 21 [2, 2, 3, 5, 5, 37, 113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime37 | exact ecPrime113

private theorem ecPrime283472027 : Nat.Prime 283472027 := by
  refine fastPratt 283472027 2 29 [2, 113, 1254301] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime113 | exact ecPrime1254301

private theorem ecPrime9386609563414103753 : Nat.Prime 9386609563414103753 := by
  refine fastPratt 9386609563414103753 3 64 [2, 2, 2, 1609, 2572483, 283472027] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1609 | exact ecPrime2572483 | exact ecPrime283472027

public theorem primeLeaf : Nat.Prime 9386609563414103753 := ecPrime9386609563414103753

end TailCertificate.DNew.P0896F1

public theorem TailCertificate.DNew.prime_9386609563414103753 : Nat.Prime 9386609563414103753 := TailCertificate.DNew.P0896F1.primeLeaf

#print axioms TailCertificate.DNew.prime_9386609563414103753


namespace TailCertificate.DNew.P0896F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime184577 : Nat.Prime 184577 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2221 : Nat.Prime 2221 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1229 : Nat.Prime 1229 := by norm_num

private theorem ecPrime461415761 : Nat.Prime 461415761 := by
  refine fastPratt 461415761 3 29 [2, 2, 2, 2, 5, 13, 19, 19, 1229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime19 | exact ecPrime1229

private theorem ecPrime10279103328747846872008087 : Nat.Prime 10279103328747846872008087 := by
  refine partialOrder 10279103328747846872008087 6543440878281454074051064 43041785017602 46 [2, 3, 7, 2221, 461415761] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime2221 | exact ecPrime461415761

private theorem ecPrime512267234879778659665551902033731 : Nat.Prime 512267234879778659665551902033731 := by
  refine fastPratt 512267234879778659665551902033731 3 109 [2, 3, 3, 3, 5, 184577, 10279103328747846872008087] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime184577 | exact ecPrime10279103328747846872008087

public theorem primeLeaf : Nat.Prime 512267234879778659665551902033731 := ecPrime512267234879778659665551902033731

end TailCertificate.DNew.P0896F2

public theorem TailCertificate.DNew.prime_512267234879778659665551902033731 : Nat.Prime 512267234879778659665551902033731 := TailCertificate.DNew.P0896F2.primeLeaf

#print axioms TailCertificate.DNew.prime_512267234879778659665551902033731


namespace TailCertificate.DNew.P0896F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime2053 : Nat.Prime 2053 := by norm_num

private theorem ecPrime2273 : Nat.Prime 2273 := by norm_num

private theorem ecPrime37331753 : Nat.Prime 37331753 := by
  refine fastPratt 37331753 3 26 [2, 2, 2, 2053, 2273] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2053 | exact ecPrime2273

private theorem ecPrime938968251457 : Nat.Prime 938968251457 := by
  refine fastPratt 938968251457 5 40 [2, 2, 2, 2, 2, 2, 3, 131, 37331753] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime131 | exact ecPrime37331753

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime7829 : Nat.Prime 7829 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime9473 : Nat.Prime 9473 := by norm_num

private theorem ecPrime79194281 : Nat.Prime 79194281 := by
  refine fastPratt 79194281 3 27 [2, 2, 2, 5, 11, 19, 9473] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime19 | exact ecPrime9473

private theorem ecPrime147198295104603989 : Nat.Prime 147198295104603989 := by
  refine fastPratt 147198295104603989 2 58 [2, 2, 7, 61, 139, 7829, 79194281] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime61 | exact ecPrime139 | exact ecPrime7829 | exact ecPrime79194281

private theorem ecPrime11283617678929571806504017165772582761338711621467 : Nat.Prime 11283617678929571806504017165772582761338711621467 := by
  refine partialOrder 11283617678929571806504017165772582761338711621467 1473789156410410181112972884294243778205894700658 15756455937987649912640327864922 104 [2, 3, 19, 938968251457, 147198295104603989] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime938968251457 | exact ecPrime147198295104603989

public theorem primeLeaf : Nat.Prime 11283617678929571806504017165772582761338711621467 := ecPrime11283617678929571806504017165772582761338711621467

end TailCertificate.DNew.P0896F3

public theorem TailCertificate.DNew.prime_11283617678929571806504017165772582761338711621467 : Nat.Prime 11283617678929571806504017165772582761338711621467 := TailCertificate.DNew.P0896F3.primeLeaf

#print axioms TailCertificate.DNew.prime_11283617678929571806504017165772582761338711621467

