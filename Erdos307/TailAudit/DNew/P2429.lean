module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2429F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime4796651 : Nat.Prime 4796651 := by
  refine fastPratt 4796651 2 23 [2, 5, 5, 23, 43, 97] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime43 | exact ecPrime97

public theorem primeLeaf : Nat.Prime 4796651 := ecPrime4796651

end TailCertificate.DNew.P2429F0

public theorem TailCertificate.DNew.prime_4796651 : Nat.Prime 4796651 := TailCertificate.DNew.P2429F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4796651


namespace TailCertificate.DNew.P2429F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime18773 : Nat.Prime 18773 := by norm_num

private theorem ecPrime9629122253 : Nat.Prime 9629122253 := by
  refine fastPratt 9629122253 2 34 [2, 2, 17, 19, 397, 18773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime19 | exact ecPrime397 | exact ecPrime18773

private theorem ecPrime19258244507 : Nat.Prime 19258244507 := by
  refine fastPratt 19258244507 2 35 [2, 9629122253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime9629122253

public theorem primeLeaf : Nat.Prime 19258244507 := ecPrime19258244507

end TailCertificate.DNew.P2429F1

public theorem TailCertificate.DNew.prime_19258244507 : Nat.Prime 19258244507 := TailCertificate.DNew.P2429F1.primeLeaf

#print axioms TailCertificate.DNew.prime_19258244507


namespace TailCertificate.DNew.P2429F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime2503 : Nat.Prime 2503 := by norm_num

private theorem ecPrime20849 : Nat.Prime 20849 := by norm_num

private theorem ecPrime3929 : Nat.Prime 3929 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime356830603 : Nat.Prime 356830603 := by
  refine fastPratt 356830603 5 29 [2, 3, 19, 23, 23, 61, 97] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime23 | exact ecPrime61 | exact ecPrime97

private theorem ecPrime1775626901304113162412720936013 : Nat.Prime 1775626901304113162412720936013 := by
  refine blsCheck 1775626901304113162412720936013 932510566408282609916970337817 16823849270244 6243269893511 6273 6243269893510 44 [2, 2, 3, 3929, 356830603] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3929 | exact ecPrime356830603

private theorem ecPrime555967039794117040042958852662334385667 : Nat.Prime 555967039794117040042958852662334385667 := by
  refine fastPratt 555967039794117040042958852662334385667 2 129 [2, 3, 2503, 20849, 1775626901304113162412720936013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2503 | exact ecPrime20849 | exact ecPrime1775626901304113162412720936013

public theorem primeLeaf : Nat.Prime 555967039794117040042958852662334385667 := ecPrime555967039794117040042958852662334385667

end TailCertificate.DNew.P2429F2

public theorem TailCertificate.DNew.prime_555967039794117040042958852662334385667 : Nat.Prime 555967039794117040042958852662334385667 := TailCertificate.DNew.P2429F2.primeLeaf

#print axioms TailCertificate.DNew.prime_555967039794117040042958852662334385667


namespace TailCertificate.DNew.P2429F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime1579 : Nat.Prime 1579 := by norm_num

private theorem ecPrime4155929 : Nat.Prime 4155929 := by
  refine fastPratt 4155929 6 22 [2, 2, 2, 7, 47, 1579] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime47 | exact ecPrime1579

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19183 : Nat.Prime 19183 := by norm_num

private theorem ecPrime55707433 : Nat.Prime 55707433 := by
  refine fastPratt 55707433 5 26 [2, 2, 2, 3, 11, 11, 19183] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime19183

private theorem ecPrime121584775147465030942042505748228328106202192032989337 : Nat.Prime 121584775147465030942042505748228328106202192032989337 := by
  refine blsCheck 121584775147465030942042505748228328106202192032989337 69007317440379875996780996942613599928736256032057194 10421930392592689112 3861803003396537409 1119393703048387 3861803003396537408 64 [2, 2, 2, 17, 331, 4155929, 55707433] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime331 | exact ecPrime4155929 | exact ecPrime55707433

public theorem primeLeaf : Nat.Prime 121584775147465030942042505748228328106202192032989337 := ecPrime121584775147465030942042505748228328106202192032989337

end TailCertificate.DNew.P2429F3

public theorem TailCertificate.DNew.prime_121584775147465030942042505748228328106202192032989337 : Nat.Prime 121584775147465030942042505748228328106202192032989337 := TailCertificate.DNew.P2429F3.primeLeaf

#print axioms TailCertificate.DNew.prime_121584775147465030942042505748228328106202192032989337

