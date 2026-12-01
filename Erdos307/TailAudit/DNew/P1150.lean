module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1150F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime33809 : Nat.Prime 33809 := by norm_num

public theorem primeLeaf : Nat.Prime 33809 := ecPrime33809

end TailCertificate.DNew.P1150F0

public theorem TailCertificate.DNew.prime_33809 : Nat.Prime 33809 := TailCertificate.DNew.P1150F0.primeLeaf

#print axioms TailCertificate.DNew.prime_33809


namespace TailCertificate.DNew.P1150F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime621317 : Nat.Prime 621317 := by norm_num

private theorem ecPrime3727903 : Nat.Prime 3727903 := by
  refine fastPratt 3727903 3 22 [2, 3, 621317] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime621317

public theorem primeLeaf : Nat.Prime 3727903 := ecPrime3727903

end TailCertificate.DNew.P1150F1

public theorem TailCertificate.DNew.prime_3727903 : Nat.Prime 3727903 := TailCertificate.DNew.P1150F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3727903


namespace TailCertificate.DNew.P1150F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime673567 : Nat.Prime 673567 := by norm_num

private theorem ecPrime212176956580470378929 : Nat.Prime 212176956580470378929 := by
  refine blsCheck 212176956580470378929 154694367481812679613 398751664 168280001 1334 168280000 29 [2, 2, 2, 2, 37, 673567] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime673567

public theorem primeLeaf : Nat.Prime 212176956580470378929 := ecPrime212176956580470378929

end TailCertificate.DNew.P1150F2

public theorem TailCertificate.DNew.prime_212176956580470378929 : Nat.Prime 212176956580470378929 := TailCertificate.DNew.P1150F2.primeLeaf

#print axioms TailCertificate.DNew.prime_212176956580470378929


namespace TailCertificate.DNew.P1150F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime5115937 : Nat.Prime 5115937 := by
  refine fastPratt 5115937 5 23 [2, 2, 2, 2, 2, 3, 7, 23, 331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime23 | exact ecPrime331

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime254929 : Nat.Prime 254929 := by norm_num

private theorem ecPrime6118297 : Nat.Prime 6118297 := by
  refine fastPratt 6118297 7 23 [2, 2, 2, 3, 254929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime254929

private theorem ecPrime406446966392611021883196077 : Nat.Prime 406446966392611021883196077 := by
  refine blsCheck 406446966392611021883196077 117545449397893545562586403 1052347084 778592741 367016747 778592740 30 [2, 2, 43, 6118297] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime6118297

private theorem ecPrime4158714147811430506920104977158299 : Nat.Prime 4158714147811430506920104977158299 := by
  refine fastPratt 4158714147811430506920104977158299 2 112 [2, 5115937, 406446966392611021883196077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5115937 | exact ecPrime406446966392611021883196077

public theorem primeLeaf : Nat.Prime 4158714147811430506920104977158299 := ecPrime4158714147811430506920104977158299

end TailCertificate.DNew.P1150F3

public theorem TailCertificate.DNew.prime_4158714147811430506920104977158299 : Nat.Prime 4158714147811430506920104977158299 := TailCertificate.DNew.P1150F3.primeLeaf

#print axioms TailCertificate.DNew.prime_4158714147811430506920104977158299


namespace TailCertificate.DNew.P1150F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime155154169 : Nat.Prime 155154169 := by
  refine fastPratt 155154169 31 28 [2, 2, 2, 3, 3, 13, 13, 41, 311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime41 | exact ecPrime311

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime221159 : Nat.Prime 221159 := by norm_num

private theorem ecPrime267160073 : Nat.Prime 267160073 := by
  refine fastPratt 267160073 3 28 [2, 2, 2, 151, 221159] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime151 | exact ecPrime221159

private theorem ecPrime5719906322904466163948516631262855582313444660687 : Nat.Prime 5719906322904466163948516631262855582313444660687 := by
  refine blsCheck 5719906322904466163948516631262855582313444660687 536725086130857635261116288140394456793254799812 82901998232588674 34670433942433269 832259802036505 34670433942433268 57 [2, 155154169, 267160073] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime155154169 | exact ecPrime267160073

public theorem primeLeaf : Nat.Prime 5719906322904466163948516631262855582313444660687 := ecPrime5719906322904466163948516631262855582313444660687

end TailCertificate.DNew.P1150F4

public theorem TailCertificate.DNew.prime_5719906322904466163948516631262855582313444660687 : Nat.Prime 5719906322904466163948516631262855582313444660687 := TailCertificate.DNew.P1150F4.primeLeaf

#print axioms TailCertificate.DNew.prime_5719906322904466163948516631262855582313444660687

