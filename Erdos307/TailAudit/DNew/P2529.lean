module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2529F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime28477 : Nat.Prime 28477 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime3209 : Nat.Prime 3209 := by norm_num

private theorem ecPrime184960343 : Nat.Prime 184960343 := by
  refine fastPratt 184960343 5 28 [2, 7, 23, 179, 3209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23 | exact ecPrime179 | exact ecPrime3209

private theorem ecPrime68805247597 : Nat.Prime 68805247597 := by
  refine fastPratt 68805247597 6 37 [2, 2, 3, 31, 184960343] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime184960343

private theorem ecPrime7837468143279077 : Nat.Prime 7837468143279077 := by
  refine fastPratt 7837468143279077 2 53 [2, 2, 28477, 68805247597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime28477 | exact ecPrime68805247597

private theorem ecPrime262774631907860893657 : Nat.Prime 262774631907860893657 := by
  refine fastPratt 262774631907860893657 5 68 [2, 2, 2, 3, 11, 127, 7837468143279077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime127 | exact ecPrime7837468143279077

public theorem primeLeaf : Nat.Prime 262774631907860893657 := ecPrime262774631907860893657

end TailCertificate.DNew.P2529F0

public theorem TailCertificate.DNew.prime_262774631907860893657 : Nat.Prime 262774631907860893657 := TailCertificate.DNew.P2529F0.primeLeaf

#print axioms TailCertificate.DNew.prime_262774631907860893657


namespace TailCertificate.DNew.P2529F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1549 : Nat.Prime 1549 := by norm_num

private theorem ecPrime1789 : Nat.Prime 1789 := by norm_num

private theorem ecPrime17971 : Nat.Prime 17971 := by norm_num

private theorem ecPrime793918338635771176113375811 : Nat.Prime 793918338635771176113375811 := by
  refine blsCheck 793918338635771176113375811 66267699447063716568048012 10458112209510 2707330076561 7 2707330076560 44 [2, 3, 5, 7, 1549, 1789, 17971] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime1549 | exact ecPrime1789 | exact ecPrime17971

public theorem primeLeaf : Nat.Prime 793918338635771176113375811 := ecPrime793918338635771176113375811

end TailCertificate.DNew.P2529F1

public theorem TailCertificate.DNew.prime_793918338635771176113375811 : Nat.Prime 793918338635771176113375811 := TailCertificate.DNew.P2529F1.primeLeaf

#print axioms TailCertificate.DNew.prime_793918338635771176113375811


namespace TailCertificate.DNew.P2529F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23087 : Nat.Prime 23087 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime44089 : Nat.Prime 44089 := by norm_num

private theorem ecPrime9435047 : Nat.Prime 9435047 := by
  refine fastPratt 9435047 5 24 [2, 107, 44089] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime107 | exact ecPrime44089

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime19697 : Nat.Prime 19697 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime4027 : Nat.Prime 4027 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime7243 : Nat.Prime 7243 := by norm_num

private theorem ecPrime1781779 : Nat.Prime 1781779 := by
  refine fastPratt 1781779 3 21 [2, 3, 41, 7243] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime7243

private theorem ecPrime387462097783 : Nat.Prime 387462097783 := by
  refine fastPratt 387462097783 5 39 [2, 3, 3, 3, 4027, 1781779] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4027 | exact ecPrime1781779

private theorem ecPrime459711570863752553237 : Nat.Prime 459711570863752553237 := by
  refine fastPratt 459711570863752553237 2 69 [2, 2, 11, 37, 37, 19697, 387462097783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime37 | exact ecPrime19697 | exact ecPrime387462097783

private theorem ecPrime2996112955213518047976568055198640022895548118516878653700809624593 : Nat.Prime 2996112955213518047976568055198640022895548118516878653700809624593 := by
  refine blsCheck 2996112955213518047976568055198640022895548118516878653700809624593 2578198226563410754980427449334020105870165658531659267068091792738 1602200963322287948130419994369488 267797260246898707947581934776421 1 267797260246898707947581934776420 111 [2, 2, 2, 2, 23087, 9435047, 459711570863752553237] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23087 | exact ecPrime9435047 | exact ecPrime459711570863752553237

public theorem primeLeaf : Nat.Prime 2996112955213518047976568055198640022895548118516878653700809624593 := ecPrime2996112955213518047976568055198640022895548118516878653700809624593

end TailCertificate.DNew.P2529F2

public theorem TailCertificate.DNew.prime_2996112955213518047976568055198640022895548118516878653700809624593 : Nat.Prime 2996112955213518047976568055198640022895548118516878653700809624593 := TailCertificate.DNew.P2529F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2996112955213518047976568055198640022895548118516878653700809624593

