module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1397F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime9337 : Nat.Prime 9337 := by norm_num

private theorem ecPrime985007 : Nat.Prime 985007 := by norm_num

private theorem ecPrime534203 : Nat.Prime 534203 := by norm_num

private theorem ecPrime1068407 : Nat.Prime 1068407 := by
  refine fastPratt 1068407 5 21 [2, 534203] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime534203

private theorem ecPrime1100386081762893492017196893103393468492713331324673 : Nat.Prime 1100386081762893492017196893103393468492713331324673 := by
  refine blsCheck 1100386081762893492017196893103393468492713331324673 47899261303178735393653260778836388428087398172262 475428453532854619392 393659374474156321939 4868271031 393659374474156321938 69 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 9337, 985007, 1068407] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime9337 | exact ecPrime985007 | exact ecPrime1068407

public theorem primeLeaf : Nat.Prime 1100386081762893492017196893103393468492713331324673 := ecPrime1100386081762893492017196893103393468492713331324673

end TailCertificate.DNew.P1397F0

public theorem TailCertificate.DNew.prime_1100386081762893492017196893103393468492713331324673 : Nat.Prime 1100386081762893492017196893103393468492713331324673 := TailCertificate.DNew.P1397F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1100386081762893492017196893103393468492713331324673


namespace TailCertificate.DNew.P1397F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime79231 : Nat.Prime 79231 := by norm_num

private theorem ecPrime503 : Nat.Prime 503 := by norm_num

private theorem ecPrime92251 : Nat.Prime 92251 := by norm_num

private theorem ecPrime928045061 : Nat.Prime 928045061 := by
  refine fastPratt 928045061 2 30 [2, 2, 5, 503, 92251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime503 | exact ecPrime92251

private theorem ecPrime43382663554573691 : Nat.Prime 43382663554573691 := by
  refine fastPratt 43382663554573691 2 56 [2, 5, 59, 79231, 928045061] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime59 | exact ecPrime79231 | exact ecPrime928045061

private theorem ecPrime2984498051298937634985443239382584800652654563215816431 : Nat.Prime 2984498051298937634985443239382584800652654563215816431 := by
  refine blsCheck 2984498051298937634985443239382584800652654563215816431 1547636291096669244674398671948960257810924176718465195 563540799573912246090 104080776493159141027 9397678251220 104080776493159141026 69 [2, 3, 5, 433, 43382663554573691] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime433 | exact ecPrime43382663554573691

public theorem primeLeaf : Nat.Prime 2984498051298937634985443239382584800652654563215816431 := ecPrime2984498051298937634985443239382584800652654563215816431

end TailCertificate.DNew.P1397F1

public theorem TailCertificate.DNew.prime_2984498051298937634985443239382584800652654563215816431 : Nat.Prime 2984498051298937634985443239382584800652654563215816431 := TailCertificate.DNew.P1397F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2984498051298937634985443239382584800652654563215816431

