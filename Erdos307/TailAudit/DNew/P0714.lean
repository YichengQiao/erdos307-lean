module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0714F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime89501 : Nat.Prime 89501 := by norm_num

private theorem ecPrime1015120343 : Nat.Prime 1015120343 := by
  refine fastPratt 1015120343 5 30 [2, 53, 107, 89501] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime107 | exact ecPrime89501

public theorem primeLeaf : Nat.Prime 1015120343 := ecPrime1015120343

end TailCertificate.DNew.P0714F0

public theorem TailCertificate.DNew.prime_1015120343 : Nat.Prime 1015120343 := TailCertificate.DNew.P0714F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1015120343


namespace TailCertificate.DNew.P0714F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime31159 : Nat.Prime 31159 := by norm_num

private theorem ecPrime62851 : Nat.Prime 62851 := by norm_num

private theorem ecPrime854454378011173 : Nat.Prime 854454378011173 := by
  refine fastPratt 854454378011173 5 50 [2, 2, 3, 103, 353, 31159, 62851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime103 | exact ecPrime353 | exact ecPrime31159 | exact ecPrime62851

public theorem primeLeaf : Nat.Prime 854454378011173 := ecPrime854454378011173

end TailCertificate.DNew.P0714F1

public theorem TailCertificate.DNew.prime_854454378011173 : Nat.Prime 854454378011173 := TailCertificate.DNew.P0714F1.primeLeaf

#print axioms TailCertificate.DNew.prime_854454378011173


namespace TailCertificate.DNew.P0714F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime41351 : Nat.Prime 41351 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime10079 : Nat.Prime 10079 := by norm_num

private theorem ecPrime67589 : Nat.Prime 67589 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime12263 : Nat.Prime 12263 := by norm_num

private theorem ecPrime6327709 : Nat.Prime 6327709 := by
  refine fastPratt 6327709 2 23 [2, 2, 3, 43, 12263] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime12263

private theorem ecPrime120697422562485413 : Nat.Prime 120697422562485413 := by
  refine fastPratt 120697422562485413 2 57 [2, 2, 7, 10079, 67589, 6327709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime10079 | exact ecPrime67589 | exact ecPrime6327709

private theorem ecPrime49066538776676231580968397479504434145389 : Nat.Prime 49066538776676231580968397479504434145389 := by
  refine partialOrder 49066538776676231580968397479504434145389 46218720722385259080858486053892291362375 59891509444576011755556 76 [2, 2, 3, 41351, 120697422562485413] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41351 | exact ecPrime120697422562485413

public theorem primeLeaf : Nat.Prime 49066538776676231580968397479504434145389 := ecPrime49066538776676231580968397479504434145389

end TailCertificate.DNew.P0714F2

public theorem TailCertificate.DNew.prime_49066538776676231580968397479504434145389 : Nat.Prime 49066538776676231580968397479504434145389 := TailCertificate.DNew.P0714F2.primeLeaf

#print axioms TailCertificate.DNew.prime_49066538776676231580968397479504434145389


namespace TailCertificate.DNew.P0714F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime297289 : Nat.Prime 297289 := by norm_num

private theorem ecPrime178256862713 : Nat.Prime 178256862713 := by
  refine fastPratt 178256862713 3 38 [2, 2, 2, 241, 311, 297289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime241 | exact ecPrime311 | exact ecPrime297289

private theorem ecPrime2011 : Nat.Prime 2011 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime937 : Nat.Prime 937 := by norm_num

private theorem ecPrime200789 : Nat.Prime 200789 := by norm_num

private theorem ecPrime2633950103 : Nat.Prime 2633950103 := by
  refine fastPratt 2633950103 5 32 [2, 7, 937, 200789] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime937 | exact ecPrime200789

private theorem ecPrime68482702679 : Nat.Prime 68482702679 := by
  refine fastPratt 68482702679 19 36 [2, 13, 2633950103] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime2633950103

private theorem ecPrime275437430174939 : Nat.Prime 275437430174939 := by
  refine fastPratt 275437430174939 2 48 [2, 2011, 68482702679] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2011 | exact ecPrime68482702679

private theorem ecPrime519499221863649309701220029503184221790084303 : Nat.Prime 519499221863649309701220029503184221790084303 := by
  refine partialOrder 519499221863649309701220029503184221790084303 227600455885955758326009712184647779820711351 86118965757959206067846235278 97 [2, 877, 178256862713, 275437430174939] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime877 | exact ecPrime178256862713 | exact ecPrime275437430174939

public theorem primeLeaf : Nat.Prime 519499221863649309701220029503184221790084303 := ecPrime519499221863649309701220029503184221790084303

end TailCertificate.DNew.P0714F3

public theorem TailCertificate.DNew.prime_519499221863649309701220029503184221790084303 : Nat.Prime 519499221863649309701220029503184221790084303 := TailCertificate.DNew.P0714F3.primeLeaf

#print axioms TailCertificate.DNew.prime_519499221863649309701220029503184221790084303

