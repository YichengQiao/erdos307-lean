module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1480F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime1459 : Nat.Prime 1459 := by norm_num

private theorem ecPrime32144689 : Nat.Prime 32144689 := by
  refine fastPratt 32144689 13 25 [2, 2, 2, 2, 3, 3, 3, 3, 17, 1459] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime1459

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime31223 : Nat.Prime 31223 := by norm_num

private theorem ecPrime760280051 : Nat.Prime 760280051 := by
  refine fastPratt 760280051 2 30 [2, 5, 5, 487, 31223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime487 | exact ecPrime31223

private theorem ecPrime48877931584598279 : Nat.Prime 48877931584598279 := by
  refine fastPratt 48877931584598279 7 56 [2, 32144689, 760280051] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime32144689 | exact ecPrime760280051

public theorem primeLeaf : Nat.Prime 48877931584598279 := ecPrime48877931584598279

end TailCertificate.DNew.P1480F0

public theorem TailCertificate.DNew.prime_48877931584598279 : Nat.Prime 48877931584598279 := TailCertificate.DNew.P1480F0.primeLeaf

#print axioms TailCertificate.DNew.prime_48877931584598279


namespace TailCertificate.DNew.P1480F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime22651 : Nat.Prime 22651 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime1883227 : Nat.Prime 1883227 := by
  refine fastPratt 1883227 2 21 [2, 3, 17, 37, 499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime37 | exact ecPrime499

private theorem ecPrime5748128243788681718515509826857945209 : Nat.Prime 5748128243788681718515509826857945209 := by
  refine blsCheck 5748128243788681718515509826857945209 1116928232048430077754742927340691651 28324231251928 21408063169613 7164900866 21408063169612 45 [2, 2, 2, 83, 22651, 1883227] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime22651 | exact ecPrime1883227

private theorem ecPrime4552517569080635921064283782871492605529 : Nat.Prime 4552517569080635921064283782871492605529 := by
  refine fastPratt 4552517569080635921064283782871492605529 7 132 [2, 2, 2, 3, 3, 11, 5748128243788681718515509826857945209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime5748128243788681718515509826857945209

public theorem primeLeaf : Nat.Prime 4552517569080635921064283782871492605529 := ecPrime4552517569080635921064283782871492605529

end TailCertificate.DNew.P1480F1

public theorem TailCertificate.DNew.prime_4552517569080635921064283782871492605529 : Nat.Prime 4552517569080635921064283782871492605529 := TailCertificate.DNew.P1480F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4552517569080635921064283782871492605529


namespace TailCertificate.DNew.P1480F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime8191 : Nat.Prime 8191 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime94425451 : Nat.Prime 94425451 := by
  refine fastPratt 94425451 2 27 [2, 3, 5, 5, 7, 7, 29, 443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime29 | exact ecPrime443

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime24071 : Nat.Prime 24071 := by norm_num

private theorem ecPrime56393 : Nat.Prime 56393 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime1039 : Nat.Prime 1039 := by norm_num

private theorem ecPrime4951 : Nat.Prime 4951 := by norm_num

private theorem ecPrime63179701099 : Nat.Prime 63179701099 := by
  refine fastPratt 63179701099 2 36 [2, 3, 23, 89, 1039, 4951] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime89 | exact ecPrime1039 | exact ecPrime4951

private theorem ecPrime669823862206270517 : Nat.Prime 669823862206270517 := by
  refine fastPratt 669823862206270517 2 60 [2, 2, 47, 56393, 63179701099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime56393 | exact ecPrime63179701099

private theorem ecPrime797956445133730625593390736773 : Nat.Prime 797956445133730625593390736773 := by
  refine fastPratt 797956445133730625593390736773 2 100 [2, 2, 3, 109, 157, 241, 24071, 669823862206270517] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime109 | exact ecPrime157 | exact ecPrime241 | exact ecPrime24071 | exact ecPrime669823862206270517

private theorem ecPrime55092508884923029852218883248281467 : Nat.Prime 55092508884923029852218883248281467 := by
  refine fastPratt 55092508884923029852218883248281467 2 116 [2, 3, 37, 311, 797956445133730625593390736773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime311 | exact ecPrime797956445133730625593390736773

private theorem ecPrime11111760356113257918559646273465848852345893913 : Nat.Prime 11111760356113257918559646273465848852345893913 := by
  refine fastPratt 11111760356113257918559646273465848852345893913 5 153 [2, 2, 2, 3, 89, 94425451, 55092508884923029852218883248281467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime89 | exact ecPrime94425451 | exact ecPrime55092508884923029852218883248281467

private theorem ecPrime2920144169641013080566922624360723827098537352251487922633 : Nat.Prime 2920144169641013080566922624360723827098537352251487922633 := by
  refine fastPratt 2920144169641013080566922624360723827098537352251487922633 5 191 [2, 2, 2, 3, 3, 19, 47, 499, 8191, 11111760356113257918559646273465848852345893913] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime47 | exact ecPrime499 | exact ecPrime8191 | exact ecPrime11111760356113257918559646273465848852345893913

public theorem primeLeaf : Nat.Prime 2920144169641013080566922624360723827098537352251487922633 := ecPrime2920144169641013080566922624360723827098537352251487922633

end TailCertificate.DNew.P1480F2

public theorem TailCertificate.DNew.prime_2920144169641013080566922624360723827098537352251487922633 : Nat.Prime 2920144169641013080566922624360723827098537352251487922633 := TailCertificate.DNew.P1480F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2920144169641013080566922624360723827098537352251487922633

