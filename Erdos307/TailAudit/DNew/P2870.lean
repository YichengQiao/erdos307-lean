module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2870F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5407 : Nat.Prime 5407 := by norm_num

private theorem ecPrime437753 : Nat.Prime 437753 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime5581 : Nat.Prime 5581 := by norm_num

private theorem ecPrime1212427603 : Nat.Prime 1212427603 := by
  refine fastPratt 1212427603 3 31 [2, 3, 3, 3, 3, 3, 3, 149, 5581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime149 | exact ecPrime5581

private theorem ecPrime5739463674844382027 : Nat.Prime 5739463674844382027 := by
  refine fastPratt 5739463674844382027 2 63 [2, 5407, 437753, 1212427603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5407 | exact ecPrime437753 | exact ecPrime1212427603

public theorem primeLeaf : Nat.Prime 5739463674844382027 := ecPrime5739463674844382027

end TailCertificate.DNew.P2870F0

public theorem TailCertificate.DNew.prime_5739463674844382027 : Nat.Prime 5739463674844382027 := TailCertificate.DNew.P2870F0.primeLeaf

#print axioms TailCertificate.DNew.prime_5739463674844382027


namespace TailCertificate.DNew.P2870F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime179749 : Nat.Prime 179749 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime48787 : Nat.Prime 48787 := by norm_num

private theorem ecPrime34833919 : Nat.Prime 34833919 := by
  refine fastPratt 34833919 6 26 [2, 3, 7, 17, 48787] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime48787

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime4219 : Nat.Prime 4219 := by norm_num

private theorem ecPrime10289 : Nat.Prime 10289 := by norm_num

private theorem ecPrime1669 : Nat.Prime 1669 := by norm_num

private theorem ecPrime3469 : Nat.Prime 3469 := by norm_num

private theorem ecPrime34738567 : Nat.Prime 34738567 := by
  refine fastPratt 34738567 6 26 [2, 3, 1669, 3469] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1669 | exact ecPrime3469

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime35869 : Nat.Prime 35869 := by norm_num

private theorem ecPrime6332671951 : Nat.Prime 6332671951 := by
  refine fastPratt 6332671951 3 33 [2, 3, 5, 5, 11, 107, 35869] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime107 | exact ecPrime35869

private theorem ecPrime3076766494276629258428833750068139045251682139389155294444228094614929275648229467 : Nat.Prime 3076766494276629258428833750068139045251682139389155294444228094614929275648229467 := by
  refine blsCheck 3076766494276629258428833750068139045251682139389155294444228094614929275648229467 2884644546252450693418896826938686067963820616662560995276945550926464866810573311 35428015831812447113871603619122 8133104517406802129462431153133 2451324903527065860 8133104517406802129462431153132 105 [2, 3, 3, 11, 41, 457, 4219, 10289, 34738567, 6332671951] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime41 | exact ecPrime457 | exact ecPrime4219 | exact ecPrime10289 | exact ecPrime34738567 | exact ecPrime6332671951

private theorem ecPrime115588494823755372178456470149942788242902734825839442416721035147021241966388364965435648733463 : Nat.Prime 115588494823755372178456470149942788242902734825839442416721035147021241966388364965435648733463 := by
  refine fastPratt 115588494823755372178456470149942788242902734825839442416721035147021241966388364965435648733463 5 316 [2, 3, 179749, 34833919, 3076766494276629258428833750068139045251682139389155294444228094614929275648229467] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime179749 | exact ecPrime34833919 | exact ecPrime3076766494276629258428833750068139045251682139389155294444228094614929275648229467

public theorem primeLeaf : Nat.Prime 115588494823755372178456470149942788242902734825839442416721035147021241966388364965435648733463 := ecPrime115588494823755372178456470149942788242902734825839442416721035147021241966388364965435648733463

end TailCertificate.DNew.P2870F1

public theorem TailCertificate.DNew.prime_115588494823755372178456470149942788242902734825839442416721035147021241966388364965435648733463 : Nat.Prime 115588494823755372178456470149942788242902734825839442416721035147021241966388364965435648733463 := TailCertificate.DNew.P2870F1.primeLeaf

#print axioms TailCertificate.DNew.prime_115588494823755372178456470149942788242902734825839442416721035147021241966388364965435648733463

