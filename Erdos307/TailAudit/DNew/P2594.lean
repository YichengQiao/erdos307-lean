module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2594F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime991387 : Nat.Prime 991387 := by norm_num

private theorem ecPrime5948323 : Nat.Prime 5948323 := by
  refine fastPratt 5948323 2 23 [2, 3, 991387] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime991387

private theorem ecPrime35689939 : Nat.Prime 35689939 := by
  refine fastPratt 35689939 2 26 [2, 3, 5948323] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5948323

private theorem ecPrime13206051499780176986849 : Nat.Prime 13206051499780176986849 := by
  refine blsCheck 13206051499780176986849 4642232467470970381399 1142078048 779615149 10124 779615148 31 [2, 2, 2, 2, 2, 35689939] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime35689939

public theorem primeLeaf : Nat.Prime 13206051499780176986849 := ecPrime13206051499780176986849

end TailCertificate.DNew.P2594F0

public theorem TailCertificate.DNew.prime_13206051499780176986849 : Nat.Prime 13206051499780176986849 := TailCertificate.DNew.P2594F0.primeLeaf

#print axioms TailCertificate.DNew.prime_13206051499780176986849


namespace TailCertificate.DNew.P2594F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime280253 : Nat.Prime 280253 := by norm_num

private theorem ecPrime31948843 : Nat.Prime 31948843 := by
  refine fastPratt 31948843 3 25 [2, 3, 19, 280253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime280253

private theorem ecPrime1916930581 : Nat.Prime 1916930581 := by
  refine fastPratt 1916930581 2 31 [2, 2, 3, 5, 31948843] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime31948843

private theorem ecPrime1964299898666132552888114743 : Nat.Prime 1964299898666132552888114743 := by
  refine blsCheck 1964299898666132552888114743 1228050719640022952816873502 13836404933658 3602011073219 10 3602011073218 44 [2, 3, 3, 401, 1916930581] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime401 | exact ecPrime1916930581

public theorem primeLeaf : Nat.Prime 1964299898666132552888114743 := ecPrime1964299898666132552888114743

end TailCertificate.DNew.P2594F1

public theorem TailCertificate.DNew.prime_1964299898666132552888114743 : Nat.Prime 1964299898666132552888114743 := TailCertificate.DNew.P2594F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1964299898666132552888114743


namespace TailCertificate.DNew.P2594F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime127843 : Nat.Prime 127843 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime875969 : Nat.Prime 875969 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime1079101 : Nat.Prime 1079101 := by
  refine fastPratt 1079101 2 21 [2, 2, 3, 3, 5, 5, 11, 109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime109

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime12503 : Nat.Prime 12503 := by norm_num

private theorem ecPrime110576533 : Nat.Prime 110576533 := by
  refine fastPratt 110576533 2 27 [2, 2, 3, 11, 67, 12503] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime67 | exact ecPrime12503

private theorem ecPrime3317295991 : Nat.Prime 3317295991 := by
  refine fastPratt 3317295991 3 32 [2, 3, 5, 110576533] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime110576533

private theorem ecPrime3142467589151288489231851214192167477330458865447 : Nat.Prime 3142467589151288489231851214192167477330458865447 := by
  refine blsCheck 3142467589151288489231851214192167477330458865447 538282271865041116309551177768565893499928692807 997153862567231828918922 159975424296452005945177 3 159975424296452005945176 80 [2, 3, 53, 875969, 1079101, 3317295991] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime875969 | exact ecPrime1079101 | exact ecPrime3317295991

private theorem ecPrime72246154382664293525908910110472105187961281373101810522073 : Nat.Prime 72246154382664293525908910110472105187961281373101810522073 := by
  refine fastPratt 72246154382664293525908910110472105187961281373101810522073 5 196 [2, 2, 2, 3, 59, 127, 127843, 3142467589151288489231851214192167477330458865447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime127 | exact ecPrime127843 | exact ecPrime3142467589151288489231851214192167477330458865447

public theorem primeLeaf : Nat.Prime 72246154382664293525908910110472105187961281373101810522073 := ecPrime72246154382664293525908910110472105187961281373101810522073

end TailCertificate.DNew.P2594F2

public theorem TailCertificate.DNew.prime_72246154382664293525908910110472105187961281373101810522073 : Nat.Prime 72246154382664293525908910110472105187961281373101810522073 := TailCertificate.DNew.P2594F2.primeLeaf

#print axioms TailCertificate.DNew.prime_72246154382664293525908910110472105187961281373101810522073

