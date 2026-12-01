module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1092F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime1207121 : Nat.Prime 1207121 := by
  refine fastPratt 1207121 3 21 [2, 2, 2, 2, 5, 79, 191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime79 | exact ecPrime191

public theorem primeLeaf : Nat.Prime 1207121 := ecPrime1207121

end TailCertificate.DNew.P1092F0

public theorem TailCertificate.DNew.prime_1207121 : Nat.Prime 1207121 := TailCertificate.DNew.P1092F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1207121


namespace TailCertificate.DNew.P1092F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime1999 : Nat.Prime 1999 := by norm_num

private theorem ecPrime2671 : Nat.Prime 2671 := by norm_num

private theorem ecPrime10945624451 : Nat.Prime 10945624451 := by
  refine fastPratt 10945624451 2 34 [2, 5, 5, 41, 1999, 2671] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime41 | exact ecPrime1999 | exact ecPrime2671

public theorem primeLeaf : Nat.Prime 10945624451 := ecPrime10945624451

end TailCertificate.DNew.P1092F1

public theorem TailCertificate.DNew.prime_10945624451 : Nat.Prime 10945624451 := TailCertificate.DNew.P1092F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10945624451


namespace TailCertificate.DNew.P1092F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19597 : Nat.Prime 19597 := by norm_num

private theorem ecPrime58203091 : Nat.Prime 58203091 := by
  refine fastPratt 58203091 2 26 [2, 3, 3, 3, 5, 11, 19597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime19597

private theorem ecPrime60996839369 : Nat.Prime 60996839369 := by
  refine fastPratt 60996839369 3 36 [2, 2, 2, 131, 58203091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime131 | exact ecPrime58203091

private theorem ecPrime853955751167 : Nat.Prime 853955751167 := by
  refine fastPratt 853955751167 5 40 [2, 7, 60996839369] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime60996839369

public theorem primeLeaf : Nat.Prime 853955751167 := ecPrime853955751167

end TailCertificate.DNew.P1092F2

public theorem TailCertificate.DNew.prime_853955751167 : Nat.Prime 853955751167 := TailCertificate.DNew.P1092F2.primeLeaf

#print axioms TailCertificate.DNew.prime_853955751167


namespace TailCertificate.DNew.P1092F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime8513 : Nat.Prime 8513 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime118669 : Nat.Prime 118669 := by norm_num

private theorem ecPrime2610719 : Nat.Prime 2610719 := by
  refine fastPratt 2610719 11 22 [2, 11, 118669] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime118669

private theorem ecPrime31328629 : Nat.Prime 31328629 := by
  refine fastPratt 31328629 2 25 [2, 2, 3, 2610719] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2610719

private theorem ecPrime4284278738427329 : Nat.Prime 4284278738427329 := by
  refine fastPratt 4284278738427329 3 52 [2, 2, 2, 2, 2, 2, 251, 8513, 31328629] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime251 | exact ecPrime8513 | exact ecPrime31328629

private theorem ecPrime8568557476854659 : Nat.Prime 8568557476854659 := by
  refine fastPratt 8568557476854659 2 53 [2, 4284278738427329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4284278738427329

public theorem primeLeaf : Nat.Prime 8568557476854659 := ecPrime8568557476854659

end TailCertificate.DNew.P1092F3

public theorem TailCertificate.DNew.prime_8568557476854659 : Nat.Prime 8568557476854659 := TailCertificate.DNew.P1092F3.primeLeaf

#print axioms TailCertificate.DNew.prime_8568557476854659


namespace TailCertificate.DNew.P1092F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime4093 : Nat.Prime 4093 := by norm_num

private theorem ecPrime26571757 : Nat.Prime 26571757 := by
  refine fastPratt 26571757 2 25 [2, 2, 3, 541, 4093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime541 | exact ecPrime4093

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime989173 : Nat.Prime 989173 := by norm_num

private theorem ecPrime3873601469 : Nat.Prime 3873601469 := by
  refine fastPratt 3873601469 3 32 [2, 2, 11, 89, 989173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime89 | exact ecPrime989173

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime46451 : Nat.Prime 46451 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime1014989 : Nat.Prime 1014989 := by
  refine fastPratt 1014989 2 20 [2, 2, 13, 131, 149] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime131 | exact ecPrime149

private theorem ecPrime20299781 : Nat.Prime 20299781 := by
  refine fastPratt 20299781 2 25 [2, 2, 5, 1014989] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1014989

private theorem ecPrime151882961443 : Nat.Prime 151882961443 := by
  refine fastPratt 151882961443 2 38 [2, 3, 29, 43, 20299781] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime43 | exact ecPrime20299781

private theorem ecPrime32808937838201241753790580292088703314463041 : Nat.Prime 32808937838201241753790580292088703314463041 := by
  refine partialOrder 32808937838201241753790580292088703314463041 6876561032344406130392476810853589131814698 211971790068406324340160 78 [2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 263, 46451, 151882961443] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime17 | exact ecPrime263 | exact ecPrime46451 | exact ecPrime151882961443

private theorem ecPrime146330923720690684179237648316832216356692236392297879263780188197 : Nat.Prime 146330923720690684179237648316832216356692236392297879263780188197 := by
  refine fastPratt 146330923720690684179237648316832216356692236392297879263780188197 2 217 [2, 2, 3, 23, 157, 26571757, 3873601469, 32808937838201241753790580292088703314463041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime157 | exact ecPrime26571757 | exact ecPrime3873601469 | exact ecPrime32808937838201241753790580292088703314463041

public theorem primeLeaf : Nat.Prime 146330923720690684179237648316832216356692236392297879263780188197 := ecPrime146330923720690684179237648316832216356692236392297879263780188197

end TailCertificate.DNew.P1092F4

public theorem TailCertificate.DNew.prime_146330923720690684179237648316832216356692236392297879263780188197 : Nat.Prime 146330923720690684179237648316832216356692236392297879263780188197 := TailCertificate.DNew.P1092F4.primeLeaf

#print axioms TailCertificate.DNew.prime_146330923720690684179237648316832216356692236392297879263780188197

