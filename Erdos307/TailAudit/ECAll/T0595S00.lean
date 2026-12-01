module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0595
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime431 : Nat.Prime 431 := by norm_num

private theorem ecPrime89611 : Nat.Prime 89611 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime382267 : Nat.Prime 382267 := by norm_num

private theorem ecPrime1712556161 : Nat.Prime 1712556161 := by
  refine fastPratt 1712556161 3 31 [2, 2, 2, 2, 2, 2, 2, 5, 7, 382267] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime382267

private theorem ecPrime622337 : Nat.Prime 622337 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime3328601 : Nat.Prime 3328601 := by
  refine fastPratt 3328601 7 22 [2, 2, 2, 5, 5, 11, 17, 89] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime17 | exact ecPrime89

private theorem ecPrime491 : Nat.Prime 491 := by norm_num

private theorem ecPrime127493 : Nat.Prime 127493 := by norm_num

private theorem ecPrime434187100969 : Nat.Prime 434187100969 := by
  refine fastPratt 434187100969 7 39 [2, 2, 2, 3, 17, 17, 491, 127493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime491 | exact ecPrime127493

private theorem ecPrime41073651933686362973840744215855868014889246340747792103968555979 : Nat.Prime 41073651933686362973840744215855868014889246340747792103968555979 := by
  refine blsCheck 41073651933686362973840744215855868014889246340747792103968555979 29378323450581440713699063151327789260213621227316578386859572513 5396541594559975049162118 507464558325408247205081 1410367400055205 507464558325408247205080 83 [2, 3, 622337, 3328601, 434187100969] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime622337 | exact ecPrime3328601 | exact ecPrime434187100969

private theorem ecPrime4238101302010256351418950796692522591087466921580584622101717351032312010191155923241 : Nat.Prime 4238101302010256351418950796692522591087466921580584622101717351032312010191155923241 := by
  refine fastPratt 4238101302010256351418950796692522591087466921580584622101717351032312010191155923241 7 282 [2, 2, 2, 3, 5, 13, 431, 89611, 1712556161, 41073651933686362973840744215855868014889246340747792103968555979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime431 | exact ecPrime89611 | exact ecPrime1712556161 | exact ecPrime41073651933686362973840744215855868014889246340747792103968555979

public theorem hybridPrime4238101302010256351418950796692522591087466921580584622101717351032312010191155923241 : Nat.Prime 4238101302010256351418950796692522591087466921580584622101717351032312010191155923241 := ecPrime4238101302010256351418950796692522591087466921580584622101717351032312010191155923241

end TailCertificate.ECAll.T0595
