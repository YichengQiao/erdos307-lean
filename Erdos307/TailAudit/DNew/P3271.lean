module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3271F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime13816921 : Nat.Prime 13816921 := by
  refine fastPratt 13816921 7 24 [2, 2, 2, 3, 5, 13, 17, 521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime17 | exact ecPrime521

private theorem ecPrime3001 : Nat.Prime 3001 := by norm_num

private theorem ecPrime28089361 : Nat.Prime 28089361 := by
  refine fastPratt 28089361 14 25 [2, 2, 2, 2, 3, 3, 5, 13, 3001] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime3001

private theorem ecPrime1427 : Nat.Prime 1427 := by norm_num

private theorem ecPrime8623 : Nat.Prime 8623 := by norm_num

private theorem ecPrime24610043 : Nat.Prime 24610043 := by
  refine fastPratt 24610043 2 25 [2, 1427, 8623] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1427 | exact ecPrime8623

private theorem ecPrime590641033 : Nat.Prime 590641033 := by
  refine fastPratt 590641033 5 30 [2, 2, 2, 3, 24610043] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime24610043

private theorem ecPrime1700643724644141577110204519913439134551237108911757767 : Nat.Prime 1700643724644141577110204519913439134551237108911757767 := by
  refine blsCheck 1700643724644141577110204519913439134551237108911757767 1028754641109388592076875558789663218600785002590980905 10544708554000149234782158 8575773897529669349125825 15294 8575773897529669349125824 84 [2, 23, 13816921, 28089361, 590641033] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime13816921 | exact ecPrime28089361 | exact ecPrime590641033

public theorem primeLeaf : Nat.Prime 1700643724644141577110204519913439134551237108911757767 := ecPrime1700643724644141577110204519913439134551237108911757767

end TailCertificate.DNew.P3271F0

public theorem TailCertificate.DNew.prime_1700643724644141577110204519913439134551237108911757767 : Nat.Prime 1700643724644141577110204519913439134551237108911757767 := TailCertificate.DNew.P3271F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1700643724644141577110204519913439134551237108911757767


namespace TailCertificate.DNew.P3271F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime727 : Nat.Prime 727 := by norm_num

private theorem ecPrime1087 : Nat.Prime 1087 := by norm_num

private theorem ecPrime22161722431007218855339987 : Nat.Prime 22161722431007218855339987 := by
  refine blsCheck 22161722431007218855339987 5514801405081310461169773 1490872699914 1447078456123 9 1447078456122 41 [2, 3, 13, 19, 19, 67, 727, 1087] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime19 | exact ecPrime67 | exact ecPrime727 | exact ecPrime1087

private theorem ecPrime12602320200077691416068053396484069144139118367740082777 : Nat.Prime 12602320200077691416068053396484069144139118367740082777 := by
  refine blsCheck 12602320200077691416068053396484069144139118367740082777 10493928870437704374978400721200281300503573563483349829 531881338344173252528159688 291077790194621267044641155 44 291077790194621267044641154 89 [2, 2, 2, 3, 22161722431007218855339987] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime22161722431007218855339987

public theorem primeLeaf : Nat.Prime 12602320200077691416068053396484069144139118367740082777 := ecPrime12602320200077691416068053396484069144139118367740082777

end TailCertificate.DNew.P3271F1

public theorem TailCertificate.DNew.prime_12602320200077691416068053396484069144139118367740082777 : Nat.Prime 12602320200077691416068053396484069144139118367740082777 := TailCertificate.DNew.P3271F1.primeLeaf

#print axioms TailCertificate.DNew.prime_12602320200077691416068053396484069144139118367740082777

