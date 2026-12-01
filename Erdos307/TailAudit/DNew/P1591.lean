module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1591F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime6449 : Nat.Prime 6449 := by norm_num

private theorem ecPrime885737 : Nat.Prime 885737 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime778763 : Nat.Prime 778763 := by norm_num

private theorem ecPrime4672579 : Nat.Prime 4672579 := by
  refine fastPratt 4672579 3 23 [2, 3, 778763] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime778763

private theorem ecPrime5551587018807986417 : Nat.Prime 5551587018807986417 := by
  refine fastPratt 5551587018807986417 3 63 [2, 2, 2, 2, 13, 6449, 885737, 4672579] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime6449 | exact ecPrime885737 | exact ecPrime4672579

public theorem primeLeaf : Nat.Prime 5551587018807986417 := ecPrime5551587018807986417

end TailCertificate.DNew.P1591F0

public theorem TailCertificate.DNew.prime_5551587018807986417 : Nat.Prime 5551587018807986417 := TailCertificate.DNew.P1591F0.primeLeaf

#print axioms TailCertificate.DNew.prime_5551587018807986417


namespace TailCertificate.DNew.P1591F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime7069 : Nat.Prime 7069 := by norm_num

private theorem ecPrime7919 : Nat.Prime 7919 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime21193 : Nat.Prime 21193 := by norm_num

private theorem ecPrime1331598577 : Nat.Prime 1331598577 := by
  refine fastPratt 1331598577 20 31 [2, 2, 2, 2, 3, 7, 11, 17, 21193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime17 | exact ecPrime21193

private theorem ecPrime127833463393 : Nat.Prime 127833463393 := by
  refine fastPratt 127833463393 5 37 [2, 2, 2, 2, 2, 3, 1331598577] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1331598577

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime110479 : Nat.Prime 110479 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11717 : Nat.Prime 11717 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime2267 : Nat.Prime 2267 := by norm_num

private theorem ecPrime3944581 : Nat.Prime 3944581 := by
  refine fastPratt 3944581 2 22 [2, 2, 3, 5, 29, 2267] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime2267

private theorem ecPrime259286657786971 : Nat.Prime 259286657786971 := by
  refine fastPratt 259286657786971 2 48 [2, 3, 5, 11, 17, 11717, 3944581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime17 | exact ecPrime11717 | exact ecPrime3944581

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime787 : Nat.Prime 787 := by norm_num

private theorem ecPrime30563933 : Nat.Prime 30563933 := by
  refine fastPratt 30563933 2 25 [2, 2, 7, 19, 73, 787] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime73 | exact ecPrime787

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime2389 : Nat.Prime 2389 := by norm_num

private theorem ecPrime1691413 : Nat.Prime 1691413 := by
  refine fastPratt 1691413 19 21 [2, 2, 3, 59, 2389] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime2389

private theorem ecPrime578463247 : Nat.Prime 578463247 := by
  refine fastPratt 578463247 5 30 [2, 3, 3, 19, 1691413] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime1691413

private theorem ecPrime106080671545622707 : Nat.Prime 106080671545622707 := by
  refine fastPratt 106080671545622707 2 57 [2, 3, 30563933, 578463247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime30563933 | exact ecPrime578463247

private theorem ecPrime424322686182490829 : Nat.Prime 424322686182490829 := by
  refine fastPratt 424322686182490829 2 59 [2, 2, 106080671545622707] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime106080671545622707

private theorem ecPrime4142557947124604477144667357020278883999398865818260317457588441938018627 : Nat.Prime 4142557947124604477144667357020278883999398865818260317457588441938018627 := by
  refine partialOrder 4142557947124604477144667357020278883999398865818260317457588441938018627 1981953031770765758294657894216932522611823300054272049039366135997319809 153615311903293971212687492057014991200318 137 [2, 71, 89, 110479, 259286657786971, 424322686182490829] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime71 | exact ecPrime89 | exact ecPrime110479 | exact ecPrime259286657786971 | exact ecPrime424322686182490829

private theorem ecPrime118814428958823188479868943779039867426449812952980667725537463958494795970799783137812977835369 : Nat.Prime 118814428958823188479868943779039867426449812952980667725537463958494795970799783137812977835369 := by
  refine fastPratt 118814428958823188479868943779039867426449812952980667725537463958494795970799783137812977835369 19 316 [2, 2, 2, 3, 167, 7069, 7919, 127833463393, 4142557947124604477144667357020278883999398865818260317457588441938018627] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime167 | exact ecPrime7069 | exact ecPrime7919 | exact ecPrime127833463393 | exact ecPrime4142557947124604477144667357020278883999398865818260317457588441938018627

public theorem primeLeaf : Nat.Prime 118814428958823188479868943779039867426449812952980667725537463958494795970799783137812977835369 := ecPrime118814428958823188479868943779039867426449812952980667725537463958494795970799783137812977835369

end TailCertificate.DNew.P1591F1

public theorem TailCertificate.DNew.prime_118814428958823188479868943779039867426449812952980667725537463958494795970799783137812977835369 : Nat.Prime 118814428958823188479868943779039867426449812952980667725537463958494795970799783137812977835369 := TailCertificate.DNew.P1591F1.primeLeaf

#print axioms TailCertificate.DNew.prime_118814428958823188479868943779039867426449812952980667725537463958494795970799783137812977835369

