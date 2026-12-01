module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2636F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime236947 : Nat.Prime 236947 := by norm_num

private theorem ecPrime1522694413273063111369121 : Nat.Prime 1522694413273063111369121 := by
  refine blsCheck 1522694413273063111369121 598740122953815881973982 15657457760 1954322127 6211 1954322126 34 [2, 2, 2, 2, 2, 5, 7, 59, 236947] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime59 | exact ecPrime236947

public theorem primeLeaf : Nat.Prime 1522694413273063111369121 := ecPrime1522694413273063111369121

end TailCertificate.DNew.P2636F0

public theorem TailCertificate.DNew.prime_1522694413273063111369121 : Nat.Prime 1522694413273063111369121 := TailCertificate.DNew.P2636F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1522694413273063111369121


namespace TailCertificate.DNew.P2636F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime4621 : Nat.Prime 4621 := by norm_num

private theorem ecPrime5749 : Nat.Prime 5749 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime192877 : Nat.Prime 192877 := by norm_num

private theorem ecPrime58096481171 : Nat.Prime 58096481171 := by
  refine fastPratt 58096481171 2 36 [2, 5, 7, 13, 331, 192877] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime13 | exact ecPrime331 | exact ecPrime192877

private theorem ecPrime116192962343 : Nat.Prime 116192962343 := by
  refine fastPratt 116192962343 5 37 [2, 58096481171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime58096481171

private theorem ecPrime1429 : Nat.Prime 1429 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime2969 : Nat.Prime 2969 := by norm_num

private theorem ecPrime30426313 : Nat.Prime 30426313 := by
  refine fastPratt 30426313 5 25 [2, 2, 2, 3, 7, 61, 2969] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime61 | exact ecPrime2969

private theorem ecPrime1217417635757 : Nat.Prime 1217417635757 := by
  refine fastPratt 1217417635757 2 41 [2, 2, 7, 1429, 30426313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1429 | exact ecPrime30426313

private theorem ecPrime8707 : Nat.Prime 8707 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime36761 : Nat.Prime 36761 := by norm_num

private theorem ecPrime7572767 : Nat.Prime 7572767 := by
  refine fastPratt 7572767 5 23 [2, 103, 36761] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime103 | exact ecPrime36761

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime68055241 : Nat.Prime 68055241 := by
  refine fastPratt 68055241 26 27 [2, 2, 2, 3, 5, 11, 11, 43, 109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime43 | exact ecPrime109

private theorem ecPrime4083314461 : Nat.Prime 4083314461 := by
  refine fastPratt 4083314461 11 32 [2, 2, 3, 5, 68055241] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime68055241

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime379 : Nat.Prime 379 := by norm_num

private theorem ecPrime30999169 : Nat.Prime 30999169 := by
  refine fastPratt 30999169 7 25 [2, 2, 2, 2, 2, 2, 2, 3, 3, 71, 379] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime379

private theorem ecPrime399204461996432607637978983488657 : Nat.Prime 399204461996432607637978983488657 := by
  refine blsCheck 399204461996432607637978983488657 180066856160733280399040048234219 73902018896 73095178357 73094177099 73095178355 37 [2, 2, 2, 2, 149, 30999169] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime149 | exact ecPrime30999169

private theorem ecPrime10379316011907247798587453570705083 : Nat.Prime 10379316011907247798587453570705083 := by
  refine fastPratt 10379316011907247798587453570705083 2 113 [2, 13, 399204461996432607637978983488657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime399204461996432607637978983488657

private theorem ecPrime593348156333935983773555903537966119321473683 : Nat.Prime 593348156333935983773555903537966119321473683 := by
  refine fastPratt 593348156333935983773555903537966119321473683 2 149 [2, 7, 4083314461, 10379316011907247798587453570705083] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime4083314461 | exact ecPrime10379316011907247798587453570705083

private theorem ecPrime1408429902606979552656214720404598639506552931941831362173 : Nat.Prime 1408429902606979552656214720404598639506552931941831362173 := by
  refine fastPratt 1408429902606979552656214720404598639506552931941831362173 6 190 [2, 2, 3, 3, 8707, 7572767, 593348156333935983773555903537966119321473683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime8707 | exact ecPrime7572767 | exact ecPrime593348156333935983773555903537966119321473683

private theorem ecPrime7969198441233799723277924268181817446732415789197175154276995121898103767493144921 : Nat.Prime 7969198441233799723277924268181817446732415789197175154276995121898103767493144921 := by
  refine fastPratt 7969198441233799723277924268181817446732415789197175154276995121898103767493144921 3 273 [2, 2, 2, 5, 116192962343, 1217417635757, 1408429902606979552656214720404598639506552931941831362173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime116192962343 | exact ecPrime1217417635757 | exact ecPrime1408429902606979552656214720404598639506552931941831362173

private theorem ecPrime423421507632832085217531277921497515488687972674897923168235108281431499085217789173961619 : Nat.Prime 423421507632832085217531277921497515488687972674897923168235108281431499085217789173961619 := by
  refine fastPratt 423421507632832085217531277921497515488687972674897923168235108281431499085217789173961619 2 298 [2, 4621, 5749, 7969198441233799723277924268181817446732415789197175154276995121898103767493144921] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4621 | exact ecPrime5749 | exact ecPrime7969198441233799723277924268181817446732415789197175154276995121898103767493144921

public theorem primeLeaf : Nat.Prime 423421507632832085217531277921497515488687972674897923168235108281431499085217789173961619 := ecPrime423421507632832085217531277921497515488687972674897923168235108281431499085217789173961619

end TailCertificate.DNew.P2636F1

public theorem TailCertificate.DNew.prime_423421507632832085217531277921497515488687972674897923168235108281431499085217789173961619 : Nat.Prime 423421507632832085217531277921497515488687972674897923168235108281431499085217789173961619 := TailCertificate.DNew.P2636F1.primeLeaf

#print axioms TailCertificate.DNew.prime_423421507632832085217531277921497515488687972674897923168235108281431499085217789173961619

