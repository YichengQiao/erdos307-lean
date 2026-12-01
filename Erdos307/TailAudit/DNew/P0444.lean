module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0444F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime3833 : Nat.Prime 3833 := by norm_num

private theorem ecPrime6232459 : Nat.Prime 6232459 := by
  refine fastPratt 6232459 7 23 [2, 3, 271, 3833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime271 | exact ecPrime3833

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime14419 : Nat.Prime 14419 := by norm_num

private theorem ecPrime6488551 : Nat.Prime 6488551 := by
  refine fastPratt 6488551 12 23 [2, 3, 3, 5, 5, 14419] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime14419

private theorem ecPrime79342550286895459 : Nat.Prime 79342550286895459 := by
  refine fastPratt 79342550286895459 2 57 [2, 3, 3, 109, 6232459, 6488551] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime109 | exact ecPrime6232459 | exact ecPrime6488551

public theorem primeLeaf : Nat.Prime 79342550286895459 := ecPrime79342550286895459

end TailCertificate.DNew.P0444F0

public theorem TailCertificate.DNew.prime_79342550286895459 : Nat.Prime 79342550286895459 := TailCertificate.DNew.P0444F0.primeLeaf

#print axioms TailCertificate.DNew.prime_79342550286895459


namespace TailCertificate.DNew.P0444F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime36973 : Nat.Prime 36973 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime3803 : Nat.Prime 3803 := by norm_num

private theorem ecPrime10701643 : Nat.Prime 10701643 := by
  refine fastPratt 10701643 2 24 [2, 3, 7, 67, 3803] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime67 | exact ecPrime3803

private theorem ecPrime227120975209966080277 : Nat.Prime 227120975209966080277 := by
  refine fastPratt 227120975209966080277 13 68 [2, 2, 3, 3, 11, 19, 23, 31, 107, 36973, 10701643] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime19 | exact ecPrime23 | exact ecPrime31 | exact ecPrime107 | exact ecPrime36973 | exact ecPrime10701643

public theorem primeLeaf : Nat.Prime 227120975209966080277 := ecPrime227120975209966080277

end TailCertificate.DNew.P0444F1

public theorem TailCertificate.DNew.prime_227120975209966080277 : Nat.Prime 227120975209966080277 := TailCertificate.DNew.P0444F1.primeLeaf

#print axioms TailCertificate.DNew.prime_227120975209966080277


namespace TailCertificate.DNew.P0444F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime1069 : Nat.Prime 1069 := by norm_num

private theorem ecPrime2347 : Nat.Prime 2347 := by norm_num

private theorem ecPrime557 : Nat.Prime 557 := by norm_num

private theorem ecPrime2939 : Nat.Prime 2939 := by norm_num

private theorem ecPrime285557 : Nat.Prime 285557 := by norm_num

private theorem ecPrime934926753623 : Nat.Prime 934926753623 := by
  refine fastPratt 934926753623 5 40 [2, 557, 2939, 285557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime557 | exact ecPrime2939 | exact ecPrime285557

private theorem ecPrime315399855007677134750941 : Nat.Prime 315399855007677134750941 := by
  refine fastPratt 315399855007677134750941 10 79 [2, 2, 3, 3, 3, 3, 5, 83, 1069, 2347, 934926753623] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime83 | exact ecPrime1069 | exact ecPrime2347 | exact ecPrime934926753623

public theorem primeLeaf : Nat.Prime 315399855007677134750941 := ecPrime315399855007677134750941

end TailCertificate.DNew.P0444F2

public theorem TailCertificate.DNew.prime_315399855007677134750941 : Nat.Prime 315399855007677134750941 := TailCertificate.DNew.P0444F2.primeLeaf

#print axioms TailCertificate.DNew.prime_315399855007677134750941


namespace TailCertificate.DNew.P0444F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime30269 : Nat.Prime 30269 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2729 : Nat.Prime 2729 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime3779 : Nat.Prime 3779 := by norm_num

private theorem ecPrime97392389 : Nat.Prime 97392389 := by
  refine fastPratt 97392389 2 27 [2, 2, 17, 379, 3779] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime379 | exact ecPrime3779

private theorem ecPrime62136344183 : Nat.Prime 62136344183 := by
  refine fastPratt 62136344183 5 36 [2, 11, 29, 97392389] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime29 | exact ecPrime97392389

private theorem ecPrime4747962331711397 : Nat.Prime 4747962331711397 := by
  refine fastPratt 4747962331711397 3 53 [2, 2, 7, 2729, 62136344183] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime2729 | exact ecPrime62136344183

private theorem ecPrime85463321970805147 : Nat.Prime 85463321970805147 := by
  refine fastPratt 85463321970805147 3 57 [2, 3, 3, 4747962331711397] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4747962331711397

private theorem ecPrime13493214550902113987536289 : Nat.Prime 13493214550902113987536289 := by
  refine fastPratt 13493214550902113987536289 3 84 [2, 2, 2, 2, 2, 163, 30269, 85463321970805147] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime163 | exact ecPrime30269 | exact ecPrime85463321970805147

public theorem primeLeaf : Nat.Prime 13493214550902113987536289 := ecPrime13493214550902113987536289

end TailCertificate.DNew.P0444F3

public theorem TailCertificate.DNew.prime_13493214550902113987536289 : Nat.Prime 13493214550902113987536289 := TailCertificate.DNew.P0444F3.primeLeaf

#print axioms TailCertificate.DNew.prime_13493214550902113987536289


namespace TailCertificate.DNew.P0444F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime702599 : Nat.Prime 702599 := by norm_num

private theorem ecPrime51992327 : Nat.Prime 51992327 := by
  refine fastPratt 51992327 5 26 [2, 37, 702599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime702599

private theorem ecPrime9054881144176829014072478299 : Nat.Prime 9054881144176829014072478299 := by
  refine blsCheck 9054881144176829014072478299 3267270968404672572304232145 89530787094 45084390971 1129634 45084390970 37 [2, 3, 7, 41, 51992327] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime41 | exact ecPrime51992327

public theorem primeLeaf : Nat.Prime 9054881144176829014072478299 := ecPrime9054881144176829014072478299

end TailCertificate.DNew.P0444F4

public theorem TailCertificate.DNew.prime_9054881144176829014072478299 : Nat.Prime 9054881144176829014072478299 := TailCertificate.DNew.P0444F4.primeLeaf

#print axioms TailCertificate.DNew.prime_9054881144176829014072478299

