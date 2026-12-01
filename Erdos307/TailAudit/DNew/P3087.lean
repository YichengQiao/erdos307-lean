module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3087F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime823 : Nat.Prime 823 := by norm_num

private theorem ecPrime5879 : Nat.Prime 5879 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7499 : Nat.Prime 7499 := by norm_num

private theorem ecPrime63841 : Nat.Prime 63841 := by norm_num

private theorem ecPrime14362309771 : Nat.Prime 14362309771 := by
  refine fastPratt 14362309771 10 34 [2, 3, 5, 7499, 63841] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7499 | exact ecPrime63841

private theorem ecPrime168872038287419 : Nat.Prime 168872038287419 := by
  refine fastPratt 168872038287419 2 48 [2, 5879, 14362309771] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5879 | exact ecPrime14362309771

private theorem ecPrime14710655696241234663103 : Nat.Prime 14710655696241234663103 := by
  refine fastPratt 14710655696241234663103 3 74 [2, 3, 13, 23, 59, 823, 168872038287419] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime23 | exact ecPrime59 | exact ecPrime823 | exact ecPrime168872038287419

public theorem primeLeaf : Nat.Prime 14710655696241234663103 := ecPrime14710655696241234663103

end TailCertificate.DNew.P3087F0

public theorem TailCertificate.DNew.prime_14710655696241234663103 : Nat.Prime 14710655696241234663103 := TailCertificate.DNew.P3087F0.primeLeaf

#print axioms TailCertificate.DNew.prime_14710655696241234663103


namespace TailCertificate.DNew.P3087F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime47417 : Nat.Prime 47417 := by norm_num

private theorem ecPrime18871967 : Nat.Prime 18871967 := by
  refine fastPratt 18871967 5 25 [2, 199, 47417] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime199 | exact ecPrime47417

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2647 : Nat.Prime 2647 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime348949 : Nat.Prime 348949 := by norm_num

private theorem ecPrime406176637 : Nat.Prime 406176637 := by
  refine fastPratt 406176637 5 29 [2, 2, 3, 97, 348949] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime348949

private theorem ecPrime30104187627893 : Nat.Prime 30104187627893 := by
  refine fastPratt 30104187627893 2 45 [2, 2, 7, 2647, 406176637] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime2647 | exact ecPrime406176637

private theorem ecPrime200039191017498424556513087805905343587782628792485716328464213838956843946030753 : Nat.Prime 200039191017498424556513087805905343587782628792485716328464213838956843946030753 := by
  refine blsCheck 200039191017498424556513087805905343587782628792485716328464213838956843946030753 156750664559129677938808386842341155388815640191425703944494147201952778465147994 4387363038465408234877462368 627345532666121623588465039 10392210742226134080345350 627345532666121623588465038 92 [2, 2, 2, 2, 2, 3, 11, 71, 103, 18871967, 30104187627893] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime71 | exact ecPrime103 | exact ecPrime18871967 | exact ecPrime30104187627893

public theorem primeLeaf : Nat.Prime 200039191017498424556513087805905343587782628792485716328464213838956843946030753 := ecPrime200039191017498424556513087805905343587782628792485716328464213838956843946030753

end TailCertificate.DNew.P3087F1

public theorem TailCertificate.DNew.prime_200039191017498424556513087805905343587782628792485716328464213838956843946030753 : Nat.Prime 200039191017498424556513087805905343587782628792485716328464213838956843946030753 := TailCertificate.DNew.P3087F1.primeLeaf

#print axioms TailCertificate.DNew.prime_200039191017498424556513087805905343587782628792485716328464213838956843946030753

