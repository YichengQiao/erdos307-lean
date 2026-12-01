module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1198F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime23663 : Nat.Prime 23663 := by norm_num

public theorem primeLeaf : Nat.Prime 23663 := ecPrime23663

end TailCertificate.DNew.P1198F0

public theorem TailCertificate.DNew.prime_23663 : Nat.Prime 23663 := TailCertificate.DNew.P1198F0.primeLeaf

#print axioms TailCertificate.DNew.prime_23663


namespace TailCertificate.DNew.P1198F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime4673 : Nat.Prime 4673 := by norm_num

private theorem ecPrime46916921 : Nat.Prime 46916921 := by
  refine fastPratt 46916921 3 26 [2, 2, 2, 5, 251, 4673] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime251 | exact ecPrime4673

public theorem primeLeaf : Nat.Prime 46916921 := ecPrime46916921

end TailCertificate.DNew.P1198F1

public theorem TailCertificate.DNew.prime_46916921 : Nat.Prime 46916921 := TailCertificate.DNew.P1198F1.primeLeaf

#print axioms TailCertificate.DNew.prime_46916921


namespace TailCertificate.DNew.P1198F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1151 : Nat.Prime 1151 := by norm_num

private theorem ecPrime20747 : Nat.Prime 20747 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime24337 : Nat.Prime 24337 := by norm_num

private theorem ecPrime29204401 : Nat.Prime 29204401 := by
  refine fastPratt 29204401 11 25 [2, 2, 2, 2, 3, 5, 5, 24337] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime24337

private theorem ecPrime27895806695463881 : Nat.Prime 27895806695463881 := by
  refine fastPratt 27895806695463881 3 55 [2, 2, 2, 5, 1151, 20747, 29204401] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1151 | exact ecPrime20747 | exact ecPrime29204401

public theorem primeLeaf : Nat.Prime 27895806695463881 := ecPrime27895806695463881

end TailCertificate.DNew.P1198F2

public theorem TailCertificate.DNew.prime_27895806695463881 : Nat.Prime 27895806695463881 := TailCertificate.DNew.P1198F2.primeLeaf

#print axioms TailCertificate.DNew.prime_27895806695463881


namespace TailCertificate.DNew.P1198F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime691 : Nat.Prime 691 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime12611 : Nat.Prime 12611 := by norm_num

private theorem ecPrime1765541 : Nat.Prime 1765541 := by
  refine fastPratt 1765541 2 21 [2, 2, 5, 7, 12611] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime12611

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime83843 : Nat.Prime 83843 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime821 : Nat.Prime 821 := by norm_num

private theorem ecPrime58549 : Nat.Prime 58549 := by norm_num

private theorem ecPrime961374581 : Nat.Prime 961374581 := by
  refine fastPratt 961374581 2 30 [2, 2, 5, 821, 58549] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime821 | exact ecPrime58549

private theorem ecPrime1755469984907 : Nat.Prime 1755469984907 := by
  refine fastPratt 1755469984907 2 41 [2, 11, 83, 961374581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime83 | exact ecPrime961374581

private theorem ecPrime761 : Nat.Prime 761 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime1363147411 : Nat.Prime 1363147411 := by
  refine fastPratt 1363147411 10 31 [2, 3, 5, 197, 263, 877] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime197 | exact ecPrime263 | exact ecPrime877

private theorem ecPrime62704780907 : Nat.Prime 62704780907 := by
  refine fastPratt 62704780907 2 36 [2, 23, 1363147411] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime1363147411

private theorem ecPrime1717860177728173 : Nat.Prime 1717860177728173 := by
  refine fastPratt 1717860177728173 2 51 [2, 2, 3, 3, 761, 62704780907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime761 | exact ecPrime62704780907

private theorem ecPrime10307161066369039 : Nat.Prime 10307161066369039 := by
  refine fastPratt 10307161066369039 3 54 [2, 3, 1717860177728173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1717860177728173

private theorem ecPrime123685932796428469 : Nat.Prime 123685932796428469 := by
  refine fastPratt 123685932796428469 22 57 [2, 2, 3, 10307161066369039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime10307161066369039

private theorem ecPrime38513967772018118754619943888470627899984480367751048631041569628599144591 : Nat.Prime 38513967772018118754619943888470627899984480367751048631041569628599144591 := by
  refine partialOrder 38513967772018118754619943888470627899984480367751048631041569628599144591 25677655316342313736021301464436920626216593294150080253100287489026980148 661372182381914169122003978508168430770 129 [2, 3, 5, 7, 173, 83843, 1755469984907, 123685932796428469] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime173 | exact ecPrime83843 | exact ecPrime1755469984907 | exact ecPrime123685932796428469

private theorem ecPrime20016296081245681223574151468550653052263209777969892117242044363373503969876150889547 : Nat.Prime 20016296081245681223574151468550653052263209777969892117242044363373503969876150889547 := by
  refine fastPratt 20016296081245681223574151468550653052263209777969892117242044363373503969876150889547 2 284 [2, 3, 71, 691, 1765541, 38513967772018118754619943888470627899984480367751048631041569628599144591] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime691 | exact ecPrime1765541 | exact ecPrime38513967772018118754619943888470627899984480367751048631041569628599144591

public theorem primeLeaf : Nat.Prime 20016296081245681223574151468550653052263209777969892117242044363373503969876150889547 := ecPrime20016296081245681223574151468550653052263209777969892117242044363373503969876150889547

end TailCertificate.DNew.P1198F3

public theorem TailCertificate.DNew.prime_20016296081245681223574151468550653052263209777969892117242044363373503969876150889547 : Nat.Prime 20016296081245681223574151468550653052263209777969892117242044363373503969876150889547 := TailCertificate.DNew.P1198F3.primeLeaf

#print axioms TailCertificate.DNew.prime_20016296081245681223574151468550653052263209777969892117242044363373503969876150889547

