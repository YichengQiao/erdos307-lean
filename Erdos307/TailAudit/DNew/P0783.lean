module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0783F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime468109 : Nat.Prime 468109 := by norm_num

private theorem ecPrime389466689 : Nat.Prime 389466689 := by
  refine fastPratt 389466689 3 29 [2, 2, 2, 2, 2, 2, 13, 468109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime468109

public theorem primeLeaf : Nat.Prime 389466689 := ecPrime389466689

end TailCertificate.DNew.P0783F0

public theorem TailCertificate.DNew.prime_389466689 : Nat.Prime 389466689 := TailCertificate.DNew.P0783F0.primeLeaf

#print axioms TailCertificate.DNew.prime_389466689


namespace TailCertificate.DNew.P0783F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime2837 : Nat.Prime 2837 := by norm_num

private theorem ecPrime16141 : Nat.Prime 16141 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime727 : Nat.Prime 727 := by norm_num

private theorem ecPrime991 : Nat.Prime 991 := by norm_num

private theorem ecPrime1289 : Nat.Prime 1289 := by norm_num

private theorem ecPrime12037 : Nat.Prime 12037 := by norm_num

private theorem ecPrime19182116607998917 : Nat.Prime 19182116607998917 := by
  refine fastPratt 19182116607998917 2 55 [2, 2, 3, 11, 13, 727, 991, 1289, 12037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime727 | exact ecPrime991 | exact ecPrime1289 | exact ecPrime12037

private theorem ecPrime1756775619618937486491179 : Nat.Prime 1756775619618937486491179 := by
  refine fastPratt 1756775619618937486491179 2 81 [2, 2837, 16141, 19182116607998917] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2837 | exact ecPrime16141 | exact ecPrime19182116607998917

public theorem primeLeaf : Nat.Prime 1756775619618937486491179 := ecPrime1756775619618937486491179

end TailCertificate.DNew.P0783F1

public theorem TailCertificate.DNew.prime_1756775619618937486491179 : Nat.Prime 1756775619618937486491179 := TailCertificate.DNew.P0783F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1756775619618937486491179


namespace TailCertificate.DNew.P0783F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime67489 : Nat.Prime 67489 := by norm_num

private theorem ecPrime2834539 : Nat.Prime 2834539 := by
  refine fastPratt 2834539 2 22 [2, 3, 7, 67489] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime67489

private theorem ecPrime2797 : Nat.Prime 2797 := by norm_num

private theorem ecPrime26863 : Nat.Prime 26863 := by norm_num

private theorem ecPrime901629733 : Nat.Prime 901629733 := by
  refine fastPratt 901629733 6 30 [2, 2, 3, 2797, 26863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2797 | exact ecPrime26863

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime19087 : Nat.Prime 19087 := by norm_num

private theorem ecPrime1782725801 : Nat.Prime 1782725801 := by
  refine fastPratt 1782725801 6 31 [2, 2, 2, 5, 5, 467, 19087] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime467 | exact ecPrime19087

private theorem ecPrime32089064419 : Nat.Prime 32089064419 := by
  refine fastPratt 32089064419 3 35 [2, 3, 3, 1782725801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1782725801

private theorem ecPrime57189004693618690769972378963999175127615703712188169743760953254873389101 : Nat.Prime 57189004693618690769972378963999175127615703712188169743760953254873389101 := by
  refine blsCheck 57189004693618690769972378963999175127615703712188169743760953254873389101 44061688452168220470783904049301667170263350930606493483172956672852990577 8201017088499168051301645300 1452531843929325839685736747 850309643595899595 1452531843929325839685736746 93 [2, 2, 5, 5, 2834539, 901629733, 32089064419] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime2834539 | exact ecPrime901629733 | exact ecPrime32089064419

public theorem primeLeaf : Nat.Prime 57189004693618690769972378963999175127615703712188169743760953254873389101 := ecPrime57189004693618690769972378963999175127615703712188169743760953254873389101

end TailCertificate.DNew.P0783F2

public theorem TailCertificate.DNew.prime_57189004693618690769972378963999175127615703712188169743760953254873389101 : Nat.Prime 57189004693618690769972378963999175127615703712188169743760953254873389101 := TailCertificate.DNew.P0783F2.primeLeaf

#print axioms TailCertificate.DNew.prime_57189004693618690769972378963999175127615703712188169743760953254873389101

