module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0013F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5683 : Nat.Prime 5683 := by norm_num

private theorem ecPrime263304757 : Nat.Prime 263304757 := by
  refine fastPratt 263304757 5 28 [2, 2, 3, 3, 3, 3, 11, 13, 5683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime5683

public theorem primeLeaf : Nat.Prime 263304757 := ecPrime263304757

end TailCertificate.DNew.P0013F0

public theorem TailCertificate.DNew.prime_263304757 : Nat.Prime 263304757 := TailCertificate.DNew.P0013F0.primeLeaf

#print axioms TailCertificate.DNew.prime_263304757


namespace TailCertificate.DNew.P0013F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime21587 : Nat.Prime 21587 := by norm_num

private theorem ecPrime2374571 : Nat.Prime 2374571 := by
  refine fastPratt 2374571 6 22 [2, 5, 11, 21587] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime21587

private theorem ecPrime72383350993408246840603 : Nat.Prime 72383350993408246840603 := by
  refine partialOrder 72383350993408246840603 34386381691832883986323 554125139418 40 [2, 3, 19, 23, 89, 2374571] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime23 | exact ecPrime89 | exact ecPrime2374571

public theorem primeLeaf : Nat.Prime 72383350993408246840603 := ecPrime72383350993408246840603

end TailCertificate.DNew.P0013F1

public theorem TailCertificate.DNew.prime_72383350993408246840603 : Nat.Prime 72383350993408246840603 := TailCertificate.DNew.P0013F1.primeLeaf

#print axioms TailCertificate.DNew.prime_72383350993408246840603


namespace TailCertificate.DNew.P0013F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime88919 : Nat.Prime 88919 := by norm_num

private theorem ecPrime8889265373536704894133369 : Nat.Prime 8889265373536704894133369 := by
  refine blsCheck 8889265373536704894133369 673787230007800297476974 113935115784 88798937071 684 88798937070 37 [2, 2, 2, 3, 7, 29, 263, 88919] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime29 | exact ecPrime263 | exact ecPrime88919

public theorem primeLeaf : Nat.Prime 8889265373536704894133369 := ecPrime8889265373536704894133369

end TailCertificate.DNew.P0013F2

public theorem TailCertificate.DNew.prime_8889265373536704894133369 : Nat.Prime 8889265373536704894133369 := TailCertificate.DNew.P0013F2.primeLeaf

#print axioms TailCertificate.DNew.prime_8889265373536704894133369


namespace TailCertificate.DNew.P0013F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime254021 : Nat.Prime 254021 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime25073 : Nat.Prime 25073 := by norm_num

private theorem ecPrime129083 : Nat.Prime 129083 := by norm_num

private theorem ecPrime428033 : Nat.Prime 428033 := by norm_num

private theorem ecPrime534736597843547543 : Nat.Prime 534736597843547543 := by
  refine fastPratt 534736597843547543 5 59 [2, 193, 25073, 129083, 428033] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime193 | exact ecPrime25073 | exact ecPrime129083 | exact ecPrime428033

private theorem ecPrime3740384176080783591180016727792741958539260698903779391067 : Nat.Prime 3740384176080783591180016727792741958539260698903779391067 := by
  refine blsCheck 3740384176080783591180016727792741958539260698903779391067 1806926382367909968639264804694114632823515858392277673621 6245390609600468411949289134 5591052817571469925063442569 95 5591052817571469925063442568 93 [2, 3, 79, 97, 254021, 534736597843547543] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime79 | exact ecPrime97 | exact ecPrime254021 | exact ecPrime534736597843547543

public theorem primeLeaf : Nat.Prime 3740384176080783591180016727792741958539260698903779391067 := ecPrime3740384176080783591180016727792741958539260698903779391067

end TailCertificate.DNew.P0013F3

public theorem TailCertificate.DNew.prime_3740384176080783591180016727792741958539260698903779391067 : Nat.Prime 3740384176080783591180016727792741958539260698903779391067 := TailCertificate.DNew.P0013F3.primeLeaf

#print axioms TailCertificate.DNew.prime_3740384176080783591180016727792741958539260698903779391067

