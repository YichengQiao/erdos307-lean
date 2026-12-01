module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0254F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime523 : Nat.Prime 523 := by norm_num

private theorem ecPrime1471 : Nat.Prime 1471 := by norm_num

private theorem ecPrime184969 : Nat.Prime 184969 := by norm_num

private theorem ecPrime4439257 : Nat.Prime 4439257 := by
  refine fastPratt 4439257 10 23 [2, 2, 2, 3, 184969] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime184969

private theorem ecPrime33613350973361441579911 : Nat.Prime 33613350973361441579911 := by
  refine partialOrder 33613350973361441579911 23274697639657037281821 102458007167430 47 [2, 3, 5, 523, 1471, 4439257] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime523 | exact ecPrime1471 | exact ecPrime4439257

public theorem primeLeaf : Nat.Prime 33613350973361441579911 := ecPrime33613350973361441579911

end TailCertificate.DNew.P0254F0

public theorem TailCertificate.DNew.prime_33613350973361441579911 : Nat.Prime 33613350973361441579911 := TailCertificate.DNew.P0254F0.primeLeaf

#print axioms TailCertificate.DNew.prime_33613350973361441579911


namespace TailCertificate.DNew.P0254F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime613 : Nat.Prime 613 := by norm_num

private theorem ecPrime4677191 : Nat.Prime 4677191 := by
  refine fastPratt 4677191 14 23 [2, 5, 7, 109, 613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime109 | exact ecPrime613

private theorem ecPrime46725138091 : Nat.Prime 46725138091 := by
  refine fastPratt 46725138091 10 36 [2, 3, 3, 3, 5, 37, 4677191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime37 | exact ecPrime4677191

private theorem ecPrime163483556746364769694047071213 : Nat.Prime 163483556746364769694047071213 := by
  refine blsCheck 163483556746364769694047071213 110275976690071088220888406696 186900552364 4441619169 4680076 4441619168 38 [2, 2, 46725138091] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime46725138091

public theorem primeLeaf : Nat.Prime 163483556746364769694047071213 := ecPrime163483556746364769694047071213

end TailCertificate.DNew.P0254F1

public theorem TailCertificate.DNew.prime_163483556746364769694047071213 : Nat.Prime 163483556746364769694047071213 := TailCertificate.DNew.P0254F1.primeLeaf

#print axioms TailCertificate.DNew.prime_163483556746364769694047071213


namespace TailCertificate.DNew.P0254F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime2791 : Nat.Prime 2791 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime857 : Nat.Prime 857 := by norm_num

private theorem ecPrime64783 : Nat.Prime 64783 := by norm_num

private theorem ecPrime20986193719 : Nat.Prime 20986193719 := by
  refine fastPratt 20986193719 3 35 [2, 3, 3, 3, 7, 857, 64783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime857 | exact ecPrime64783

private theorem ecPrime2797 : Nat.Prime 2797 := by norm_num

private theorem ecPrime912083 : Nat.Prime 912083 := by norm_num

private theorem ecPrime1824167 : Nat.Prime 1824167 := by
  refine fastPratt 1824167 5 21 [2, 912083] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime912083

private theorem ecPrime40817560793 : Nat.Prime 40817560793 := by
  refine fastPratt 40817560793 3 36 [2, 2, 2, 2797, 1824167] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2797 | exact ecPrime1824167

private theorem ecPrime21913456384156435666738759795065365023852141170897694110373 : Nat.Prime 21913456384156435666738759795065365023852141170897694110373 := by
  refine blsCheck 21913456384156435666738759795065365023852141170897694110373 11878121640734701360204730586371993399525017293855762677304 487720184693876460908359788 139888558437613572137913895 92123 139888558437613572137913894 89 [2, 2, 3, 17, 2791, 20986193719, 40817560793] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime2791 | exact ecPrime20986193719 | exact ecPrime40817560793

public theorem primeLeaf : Nat.Prime 21913456384156435666738759795065365023852141170897694110373 := ecPrime21913456384156435666738759795065365023852141170897694110373

end TailCertificate.DNew.P0254F2

public theorem TailCertificate.DNew.prime_21913456384156435666738759795065365023852141170897694110373 : Nat.Prime 21913456384156435666738759795065365023852141170897694110373 := TailCertificate.DNew.P0254F2.primeLeaf

#print axioms TailCertificate.DNew.prime_21913456384156435666738759795065365023852141170897694110373

