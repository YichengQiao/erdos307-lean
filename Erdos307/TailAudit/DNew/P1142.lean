module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1142F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime2099 : Nat.Prime 2099 := by norm_num

private theorem ecPrime2689 : Nat.Prime 2689 := by norm_num

private theorem ecPrime146749487 : Nat.Prime 146749487 := by
  refine fastPratt 146749487 5 28 [2, 13, 2099, 2689] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime2099 | exact ecPrime2689

public theorem primeLeaf : Nat.Prime 146749487 := ecPrime146749487

end TailCertificate.DNew.P1142F0

public theorem TailCertificate.DNew.prime_146749487 : Nat.Prime 146749487 := TailCertificate.DNew.P1142F0.primeLeaf

#print axioms TailCertificate.DNew.prime_146749487


namespace TailCertificate.DNew.P1142F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime17099 : Nat.Prime 17099 := by norm_num

private theorem ecPrime61043431 : Nat.Prime 61043431 := by
  refine fastPratt 61043431 3 26 [2, 3, 5, 7, 17, 17099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime17 | exact ecPrime17099

private theorem ecPrime1342955483 : Nat.Prime 1342955483 := by
  refine fastPratt 1342955483 2 31 [2, 11, 61043431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime61043431

public theorem primeLeaf : Nat.Prime 1342955483 := ecPrime1342955483

end TailCertificate.DNew.P1142F1

public theorem TailCertificate.DNew.prime_1342955483 : Nat.Prime 1342955483 := TailCertificate.DNew.P1142F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1342955483


namespace TailCertificate.DNew.P1142F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime2137 : Nat.Prime 2137 := by norm_num

private theorem ecPrime61967 : Nat.Prime 61967 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime1031 : Nat.Prime 1031 := by norm_num

private theorem ecPrime1697 : Nat.Prime 1697 := by norm_num

private theorem ecPrime28420446222602787985649 : Nat.Prime 28420446222602787985649 := by
  refine blsCheck 28420446222602787985649 25200725813392159662103 4562975056 29424643 1365 29424642 33 [2, 2, 2, 2, 163, 1031, 1697] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime163 | exact ecPrime1031 | exact ecPrime1697

private theorem ecPrime13266503793853742764696067259882109453 : Nat.Prime 13266503793853742764696067259882109453 := by
  refine fastPratt 13266503793853742764696067259882109453 5 124 [2, 2, 3, 3, 3, 127, 257, 2137, 61967, 28420446222602787985649] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime127 | exact ecPrime257 | exact ecPrime2137 | exact ecPrime61967 | exact ecPrime28420446222602787985649

public theorem primeLeaf : Nat.Prime 13266503793853742764696067259882109453 := ecPrime13266503793853742764696067259882109453

end TailCertificate.DNew.P1142F2

public theorem TailCertificate.DNew.prime_13266503793853742764696067259882109453 : Nat.Prime 13266503793853742764696067259882109453 := TailCertificate.DNew.P1142F2.primeLeaf

#print axioms TailCertificate.DNew.prime_13266503793853742764696067259882109453


namespace TailCertificate.DNew.P1142F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime461977 : Nat.Prime 461977 := by norm_num

private theorem ecPrime1227934867 : Nat.Prime 1227934867 := by
  refine fastPratt 1227934867 2 31 [2, 3, 443, 461977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime443 | exact ecPrime461977

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime28477 : Nat.Prime 28477 := by norm_num

private theorem ecPrime88411 : Nat.Prime 88411 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime647359 : Nat.Prime 647359 := by norm_num

private theorem ecPrime6473591 : Nat.Prime 6473591 := by
  refine fastPratt 6473591 13 23 [2, 5, 647359] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime647359

private theorem ecPrime92967535182893761622784865629008117135413 : Nat.Prime 92967535182893761622784865629008117135413 := by
  refine blsCheck 92967535182893761622784865629008117135413 33878601342192574266183529456333344540564 7627665657988947636 6820646223149404925 1597 6820646223149404924 63 [2, 2, 3, 3, 13, 28477, 88411, 6473591] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime28477 | exact ecPrime88411 | exact ecPrime6473591

private theorem ecPrime5020246899876263127630382743966438325312303 : Nat.Prime 5020246899876263127630382743966438325312303 := by
  refine fastPratt 5020246899876263127630382743966438325312303 6 142 [2, 3, 3, 3, 92967535182893761622784865629008117135413] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime92967535182893761622784865629008117135413

private theorem ecPrime628782693349285590968549442106895396740518682812407503 : Nat.Prime 628782693349285590968549442106895396740518682812407503 := by
  refine fastPratt 628782693349285590968549442106895396740518682812407503 5 179 [2, 3, 17, 1227934867, 5020246899876263127630382743966438325312303] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime1227934867 | exact ecPrime5020246899876263127630382743966438325312303

public theorem primeLeaf : Nat.Prime 628782693349285590968549442106895396740518682812407503 := ecPrime628782693349285590968549442106895396740518682812407503

end TailCertificate.DNew.P1142F3

public theorem TailCertificate.DNew.prime_628782693349285590968549442106895396740518682812407503 : Nat.Prime 628782693349285590968549442106895396740518682812407503 := TailCertificate.DNew.P1142F3.primeLeaf

#print axioms TailCertificate.DNew.prime_628782693349285590968549442106895396740518682812407503

