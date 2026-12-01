module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3309F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime6217 : Nat.Prime 6217 := by norm_num

public theorem primeLeaf : Nat.Prime 6217 := ecPrime6217

end TailCertificate.DNew.P3309F0

public theorem TailCertificate.DNew.prime_6217 : Nat.Prime 6217 := TailCertificate.DNew.P3309F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6217


namespace TailCertificate.DNew.P3309F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime55733 : Nat.Prime 55733 := by norm_num

private theorem ecPrime1114661 : Nat.Prime 1114661 := by
  refine fastPratt 1114661 2 21 [2, 2, 5, 55733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime55733

private theorem ecPrime1123578289 : Nat.Prime 1123578289 := by
  refine fastPratt 1123578289 13 31 [2, 2, 2, 2, 3, 3, 7, 1114661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1114661

public theorem primeLeaf : Nat.Prime 1123578289 := ecPrime1123578289

end TailCertificate.DNew.P3309F1

public theorem TailCertificate.DNew.prime_1123578289 : Nat.Prime 1123578289 := TailCertificate.DNew.P3309F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1123578289


namespace TailCertificate.DNew.P3309F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime46237 : Nat.Prime 46237 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime30323 : Nat.Prime 30323 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3529 : Nat.Prime 3529 := by norm_num

private theorem ecPrime13120823 : Nat.Prime 13120823 := by
  refine fastPratt 13120823 5 24 [2, 11, 13, 13, 3529] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime3529

private theorem ecPrime11140156043213 : Nat.Prime 11140156043213 := by
  refine fastPratt 11140156043213 2 44 [2, 2, 7, 30323, 13120823] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime30323 | exact ecPrime13120823

private theorem ecPrime87564857144906711771 : Nat.Prime 87564857144906711771 := by
  refine fastPratt 87564857144906711771 2 67 [2, 5, 17, 46237, 11140156043213] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime46237 | exact ecPrime11140156043213

public theorem primeLeaf : Nat.Prime 87564857144906711771 := ecPrime87564857144906711771

end TailCertificate.DNew.P3309F2

public theorem TailCertificate.DNew.prime_87564857144906711771 : Nat.Prime 87564857144906711771 := TailCertificate.DNew.P3309F2.primeLeaf

#print axioms TailCertificate.DNew.prime_87564857144906711771


namespace TailCertificate.DNew.P3309F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime5485741 : Nat.Prime 5485741 := by
  refine fastPratt 5485741 2 23 [2, 2, 3, 5, 13, 13, 541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime541

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime12829 : Nat.Prime 12829 := by norm_num

private theorem ecPrime441029 : Nat.Prime 441029 := by norm_num

private theorem ecPrime1505017636907 : Nat.Prime 1505017636907 := by
  refine fastPratt 1505017636907 2 41 [2, 7, 19, 12829, 441029] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime12829 | exact ecPrime441029

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime785242147 : Nat.Prime 785242147 := by
  refine fastPratt 785242147 2 30 [2, 3, 13, 19, 19, 79, 353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime19 | exact ecPrime79 | exact ecPrime353

private theorem ecPrime5443 : Nat.Prime 5443 := by norm_num

private theorem ecPrime419 : Nat.Prime 419 := by norm_num

private theorem ecPrime5743 : Nat.Prime 5743 := by norm_num

private theorem ecPrime192505361 : Nat.Prime 192505361 := by
  refine fastPratt 192505361 3 28 [2, 2, 2, 2, 5, 419, 5743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime419 | exact ecPrime5743

private theorem ecPrime385010723 : Nat.Prime 385010723 := by
  refine fastPratt 385010723 2 29 [2, 192505361] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime192505361

private theorem ecPrime192796429606589 : Nat.Prime 192796429606589 := by
  refine fastPratt 192796429606589 2 48 [2, 2, 23, 5443, 385010723] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime5443 | exact ecPrime385010723

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime283 : Nat.Prime 283 := by norm_num

private theorem ecPrime479 : Nat.Prime 479 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime41141 : Nat.Prime 41141 := by norm_num

private theorem ecPrime277691 : Nat.Prime 277691 := by norm_num

private theorem ecPrime685212828953840947 : Nat.Prime 685212828953840947 := by
  refine fastPratt 685212828953840947 2 60 [2, 3, 3, 11, 19, 107, 149, 41141, 277691] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime19 | exact ecPrime107 | exact ecPrime149 | exact ecPrime41141 | exact ecPrime277691

private theorem ecPrime3107847988012993733651466742009 : Nat.Prime 3107847988012993733651466742009 := by
  refine fastPratt 3107847988012993733651466742009 7 102 [2, 2, 2, 3, 37, 41, 283, 479, 919, 685212828953840947] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime41 | exact ecPrime283 | exact ecPrime479 | exact ecPrime919 | exact ecPrime685212828953840947

private theorem ecPrime1198363991697852801296387548747018090858994603 : Nat.Prime 1198363991697852801296387548747018090858994603 := by
  refine fastPratt 1198363991697852801296387548747018090858994603 2 150 [2, 192796429606589, 3107847988012993733651466742009] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime192796429606589 | exact ecPrime3107847988012993733651466742009

private theorem ecPrime346290176252018856104617825100960637549136542646176811889 : Nat.Prime 346290176252018856104617825100960637549136542646176811889 := by
  refine fastPratt 346290176252018856104617825100960637549136542646176811889 3 188 [2, 2, 2, 2, 23, 785242147, 1198363991697852801296387548747018090858994603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime785242147 | exact ecPrime1198363991697852801296387548747018090858994603

private theorem ecPrime200131338527996565122634088896004149350738909894359083500487296047378044294011 : Nat.Prime 200131338527996565122634088896004149350738909894359083500487296047378044294011 := by
  refine fastPratt 200131338527996565122634088896004149350738909894359083500487296047378044294011 6 257 [2, 5, 7, 5485741, 1505017636907, 346290176252018856104617825100960637549136542646176811889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime5485741 | exact ecPrime1505017636907 | exact ecPrime346290176252018856104617825100960637549136542646176811889

public theorem primeLeaf : Nat.Prime 200131338527996565122634088896004149350738909894359083500487296047378044294011 := ecPrime200131338527996565122634088896004149350738909894359083500487296047378044294011

end TailCertificate.DNew.P3309F3

public theorem TailCertificate.DNew.prime_200131338527996565122634088896004149350738909894359083500487296047378044294011 : Nat.Prime 200131338527996565122634088896004149350738909894359083500487296047378044294011 := TailCertificate.DNew.P3309F3.primeLeaf

#print axioms TailCertificate.DNew.prime_200131338527996565122634088896004149350738909894359083500487296047378044294011

