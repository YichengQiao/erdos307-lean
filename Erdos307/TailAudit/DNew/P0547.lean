module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0547F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime36887 : Nat.Prime 36887 := by norm_num

private theorem ecPrime755861 : Nat.Prime 755861 := by norm_num

private theorem ecPrime1511723 : Nat.Prime 1511723 := by
  refine fastPratt 1511723 2 21 [2, 755861] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime755861

private theorem ecPrime69146028613241 : Nat.Prime 69146028613241 := by
  refine fastPratt 69146028613241 3 46 [2, 2, 2, 5, 31, 36887, 1511723] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime36887 | exact ecPrime1511723

public theorem primeLeaf : Nat.Prime 69146028613241 := ecPrime69146028613241

end TailCertificate.DNew.P0547F0

public theorem TailCertificate.DNew.prime_69146028613241 : Nat.Prime 69146028613241 := TailCertificate.DNew.P0547F0.primeLeaf

#print axioms TailCertificate.DNew.prime_69146028613241


namespace TailCertificate.DNew.P0547F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime937 : Nat.Prime 937 := by norm_num

private theorem ecPrime6563 : Nat.Prime 6563 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime757 : Nat.Prime 757 := by norm_num

private theorem ecPrime4447 : Nat.Prime 4447 := by norm_num

private theorem ecPrime6599 : Nat.Prime 6599 := by norm_num

private theorem ecPrime1110736751051 : Nat.Prime 1110736751051 := by
  refine fastPratt 1110736751051 2 41 [2, 5, 5, 757, 4447, 6599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime757 | exact ecPrime4447 | exact ecPrime6599

private theorem ecPrime2221473502103 : Nat.Prime 2221473502103 := by
  refine fastPratt 2221473502103 5 42 [2, 1110736751051] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1110736751051

private theorem ecPrime4528272998790071079173483 : Nat.Prime 4528272998790071079173483 := by
  refine fastPratt 4528272998790071079173483 5 82 [2, 11, 13, 19, 61, 937, 6563, 2221473502103] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime19 | exact ecPrime61 | exact ecPrime937 | exact ecPrime6563 | exact ecPrime2221473502103

public theorem primeLeaf : Nat.Prime 4528272998790071079173483 := ecPrime4528272998790071079173483

end TailCertificate.DNew.P0547F1

public theorem TailCertificate.DNew.prime_4528272998790071079173483 : Nat.Prime 4528272998790071079173483 := TailCertificate.DNew.P0547F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4528272998790071079173483


namespace TailCertificate.DNew.P0547F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime1171 : Nat.Prime 1171 := by norm_num

private theorem ecPrime5167 : Nat.Prime 5167 := by norm_num

private theorem ecPrime134564387681 : Nat.Prime 134564387681 := by
  refine fastPratt 134564387681 3 37 [2, 2, 2, 2, 2, 5, 139, 1171, 5167] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime139 | exact ecPrime1171 | exact ecPrime5167

private theorem ecPrime575935579274681 : Nat.Prime 575935579274681 := by
  refine fastPratt 575935579274681 3 50 [2, 2, 2, 5, 107, 134564387681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime107 | exact ecPrime134564387681

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime118967 : Nat.Prime 118967 := by norm_num

private theorem ecPrime13642970412119067130843 : Nat.Prime 13642970412119067130843 := by
  refine blsCheck 13642970412119067130843 12717443209696175350711 92080458 46927621 1609066 46927620 27 [2, 3, 3, 43, 118967] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime118967

private theorem ecPrime1315770207575555288389773184169657550675114697543059763354216903481 : Nat.Prime 1315770207575555288389773184169657550675114697543059763354216903481 := by
  refine partialOrder 1315770207575555288389773184169657550675114697543059763354216903481 833047722008743785451122220627654584568771606887808188802695528092 77631824025231547611046509283641170500040 136 [2, 2, 2, 5, 13, 19, 575935579274681, 13642970412119067130843] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime19 | exact ecPrime575935579274681 | exact ecPrime13642970412119067130843

private theorem ecPrime299995607327226605752868285990681921553926151039817626044761453993669 : Nat.Prime 299995607327226605752868285990681921553926151039817626044761453993669 := by
  refine fastPratt 299995607327226605752868285990681921553926151039817626044761453993669 10 228 [2, 2, 3, 19, 1315770207575555288389773184169657550675114697543059763354216903481] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime1315770207575555288389773184169657550675114697543059763354216903481

public theorem primeLeaf : Nat.Prime 299995607327226605752868285990681921553926151039817626044761453993669 := ecPrime299995607327226605752868285990681921553926151039817626044761453993669

end TailCertificate.DNew.P0547F2

public theorem TailCertificate.DNew.prime_299995607327226605752868285990681921553926151039817626044761453993669 : Nat.Prime 299995607327226605752868285990681921553926151039817626044761453993669 := TailCertificate.DNew.P0547F2.primeLeaf

#print axioms TailCertificate.DNew.prime_299995607327226605752868285990681921553926151039817626044761453993669

