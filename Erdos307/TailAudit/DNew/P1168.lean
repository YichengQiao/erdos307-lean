module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1168F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31727 : Nat.Prime 31727 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime1871 : Nat.Prime 1871 := by norm_num

private theorem ecPrime11173 : Nat.Prime 11173 := by norm_num

private theorem ecPrime3679224209 : Nat.Prime 3679224209 := by
  refine fastPratt 3679224209 3 32 [2, 2, 2, 2, 11, 1871, 11173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime1871 | exact ecPrime11173

private theorem ecPrime476261445634087441 : Nat.Prime 476261445634087441 := by
  refine fastPratt 476261445634087441 21 59 [2, 2, 2, 2, 3, 5, 17, 31727, 3679224209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime31727 | exact ecPrime3679224209

public theorem primeLeaf : Nat.Prime 476261445634087441 := ecPrime476261445634087441

end TailCertificate.DNew.P1168F0

public theorem TailCertificate.DNew.prime_476261445634087441 : Nat.Prime 476261445634087441 := TailCertificate.DNew.P1168F0.primeLeaf

#print axioms TailCertificate.DNew.prime_476261445634087441


namespace TailCertificate.DNew.P1168F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime281 : Nat.Prime 281 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime59119 : Nat.Prime 59119 := by norm_num

private theorem ecPrime1773571 : Nat.Prime 1773571 := by
  refine fastPratt 1773571 7 21 [2, 3, 5, 59119] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime59119

private theorem ecPrime28377137 : Nat.Prime 28377137 := by
  refine fastPratt 28377137 3 25 [2, 2, 2, 2, 1773571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1773571

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime6521 : Nat.Prime 6521 := by norm_num

private theorem ecPrime1108571 : Nat.Prime 1108571 := by
  refine fastPratt 1108571 6 21 [2, 5, 17, 6521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime6521

private theorem ecPrime13302853 : Nat.Prime 13302853 := by
  refine fastPratt 13302853 2 24 [2, 2, 3, 1108571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1108571

private theorem ecPrime1915610833 : Nat.Prime 1915610833 := by
  refine fastPratt 1915610833 7 31 [2, 2, 2, 2, 3, 3, 13302853] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13302853

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3109 : Nat.Prime 3109 := by norm_num

private theorem ecPrime5950627 : Nat.Prime 5950627 := by
  refine fastPratt 5950627 2 23 [2, 3, 11, 29, 3109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime29 | exact ecPrime3109

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime8819 : Nat.Prime 8819 := by norm_num

private theorem ecPrime11757878837 : Nat.Prime 11757878837 := by
  refine fastPratt 11757878837 2 34 [2, 2, 11, 157, 193, 8819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime157 | exact ecPrime193 | exact ecPrime8819

private theorem ecPrime16703 : Nat.Prime 16703 := by norm_num

private theorem ecPrime18373301 : Nat.Prime 18373301 := by
  refine fastPratt 18373301 2 25 [2, 2, 5, 5, 11, 16703] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime16703

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime21926293 : Nat.Prime 21926293 := by
  refine fastPratt 21926293 5 25 [2, 2, 3, 79, 101, 229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime79 | exact ecPrime101 | exact ecPrime229

private theorem ecPrime913863193118929898017831567915575341241158875493641 : Nat.Prime 913863193118929898017831567915575341241158875493641 := by
  refine blsCheck 913863193118929898017831567915575341241158875493641 848732933623075519085471037783426359732881527159719 145029017197149480 76903103752423253 43448158898256563 76903103752423251 58 [2, 2, 2, 3, 3, 5, 18373301, 21926293] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime18373301 | exact ecPrime21926293

private theorem ecPrime143481446905464528607395995892941111536594205901853436612126774129312797 : Nat.Prime 143481446905464528607395995892941111536594205901853436612126774129312797 := by
  refine fastPratt 143481446905464528607395995892941111536594205901853436612126774129312797 2 237 [2, 2, 3, 11, 17, 5950627, 11757878837, 913863193118929898017831567915575341241158875493641] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime17 | exact ecPrime5950627 | exact ecPrime11757878837 | exact ecPrime913863193118929898017831567915575341241158875493641

private theorem ecPrime35066943319770844035711482314364673680942775699678941210850527706032048021338783061683772753 : Nat.Prime 35066943319770844035711482314364673680942775699678941210850527706032048021338783061683772753 := by
  refine fastPratt 35066943319770844035711482314364673680942775699678941210850527706032048021338783061683772753 3 305 [2, 2, 2, 2, 281, 28377137, 1915610833, 143481446905464528607395995892941111536594205901853436612126774129312797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime281 | exact ecPrime28377137 | exact ecPrime1915610833 | exact ecPrime143481446905464528607395995892941111536594205901853436612126774129312797

public theorem primeLeaf : Nat.Prime 35066943319770844035711482314364673680942775699678941210850527706032048021338783061683772753 := ecPrime35066943319770844035711482314364673680942775699678941210850527706032048021338783061683772753

end TailCertificate.DNew.P1168F1

public theorem TailCertificate.DNew.prime_35066943319770844035711482314364673680942775699678941210850527706032048021338783061683772753 : Nat.Prime 35066943319770844035711482314364673680942775699678941210850527706032048021338783061683772753 := TailCertificate.DNew.P1168F1.primeLeaf

#print axioms TailCertificate.DNew.prime_35066943319770844035711482314364673680942775699678941210850527706032048021338783061683772753

