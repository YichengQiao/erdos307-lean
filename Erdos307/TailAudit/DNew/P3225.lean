module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3225F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime523 : Nat.Prime 523 := by norm_num

private theorem ecPrime929 : Nat.Prime 929 := by norm_num

private theorem ecPrime3886937 : Nat.Prime 3886937 := by
  refine fastPratt 3886937 3 22 [2, 2, 2, 523, 929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime523 | exact ecPrime929

private theorem ecPrime839578393 : Nat.Prime 839578393 := by
  refine fastPratt 839578393 10 30 [2, 2, 2, 3, 3, 3, 3886937] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3886937

public theorem primeLeaf : Nat.Prime 839578393 := ecPrime839578393

end TailCertificate.DNew.P3225F0

public theorem TailCertificate.DNew.prime_839578393 : Nat.Prime 839578393 := TailCertificate.DNew.P3225F0.primeLeaf

#print axioms TailCertificate.DNew.prime_839578393


namespace TailCertificate.DNew.P3225F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime12897163 : Nat.Prime 12897163 := by
  refine fastPratt 12897163 3 24 [2, 3, 3, 19, 43, 877] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime43 | exact ecPrime877

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime13608961 : Nat.Prime 13608961 := by
  refine fastPratt 13608961 26 24 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime443

private theorem ecPrime71257155569139323427098780537 : Nat.Prime 71257155569139323427098780537 := by
  refine partialOrder 71257155569139323427098780537 57624787099759154307536170370 1404135906221144 51 [2, 2, 2, 12897163, 13608961] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime12897163 | exact ecPrime13608961

public theorem primeLeaf : Nat.Prime 71257155569139323427098780537 := ecPrime71257155569139323427098780537

end TailCertificate.DNew.P3225F1

public theorem TailCertificate.DNew.prime_71257155569139323427098780537 : Nat.Prime 71257155569139323427098780537 := TailCertificate.DNew.P3225F1.primeLeaf

#print axioms TailCertificate.DNew.prime_71257155569139323427098780537


namespace TailCertificate.DNew.P3225F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3623 : Nat.Prime 3623 := by norm_num

private theorem ecPrime17291 : Nat.Prime 17291 := by norm_num

private theorem ecPrime880801 : Nat.Prime 880801 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime349 : Nat.Prime 349 := by norm_num

private theorem ecPrime17167 : Nat.Prime 17167 := by norm_num

private theorem ecPrime34057 : Nat.Prime 34057 := by norm_num

private theorem ecPrime2310198906733183 : Nat.Prime 2310198906733183 := by
  refine fastPratt 2310198906733183 3 52 [2, 3, 3, 17, 37, 349, 17167, 34057] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime37 | exact ecPrime349 | exact ecPrime17167 | exact ecPrime34057

private theorem ecPrime748076015309062916696823970881746187968169127372305729993419413319 : Nat.Prime 748076015309062916696823970881746187968169127372305729993419413319 := by
  refine blsCheck 748076015309062916696823970881746187968169127372305729993419413319 226635881403636382251583375260512517283456936933704795635067029524 254944480211036391504225345638 57718700633527326147095413537 11509448 57718700633527326147095413536 98 [2, 3623, 17291, 880801, 2310198906733183] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3623 | exact ecPrime17291 | exact ecPrime880801 | exact ecPrime2310198906733183

public theorem primeLeaf : Nat.Prime 748076015309062916696823970881746187968169127372305729993419413319 := ecPrime748076015309062916696823970881746187968169127372305729993419413319

end TailCertificate.DNew.P3225F2

public theorem TailCertificate.DNew.prime_748076015309062916696823970881746187968169127372305729993419413319 : Nat.Prime 748076015309062916696823970881746187968169127372305729993419413319 := TailCertificate.DNew.P3225F2.primeLeaf

#print axioms TailCertificate.DNew.prime_748076015309062916696823970881746187968169127372305729993419413319

