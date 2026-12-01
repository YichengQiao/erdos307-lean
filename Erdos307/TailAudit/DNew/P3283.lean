module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3283F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime630841 : Nat.Prime 630841 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime8392693 : Nat.Prime 8392693 := by
  refine fastPratt 8392693 15 24 [2, 2, 3, 7, 11, 31, 293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime31 | exact ecPrime293

private theorem ecPrime436420037 : Nat.Prime 436420037 := by
  refine fastPratt 436420037 2 29 [2, 2, 13, 8392693] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime8392693

private theorem ecPrime1030766827188822049 : Nat.Prime 1030766827188822049 := by
  refine fastPratt 1030766827188822049 19 60 [2, 2, 2, 2, 2, 3, 3, 13, 630841, 436420037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime630841 | exact ecPrime436420037

public theorem primeLeaf : Nat.Prime 1030766827188822049 := ecPrime1030766827188822049

end TailCertificate.DNew.P3283F0

public theorem TailCertificate.DNew.prime_1030766827188822049 : Nat.Prime 1030766827188822049 := TailCertificate.DNew.P3283F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1030766827188822049


namespace TailCertificate.DNew.P3283F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime46867 : Nat.Prime 46867 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime761 : Nat.Prime 761 := by norm_num

private theorem ecPrime30187 : Nat.Prime 30187 := by norm_num

private theorem ecPrime6278897 : Nat.Prime 6278897 := by
  refine fastPratt 6278897 3 23 [2, 2, 2, 2, 13, 30187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime30187

private theorem ecPrime41475128555561 : Nat.Prime 41475128555561 := by
  refine fastPratt 41475128555561 3 46 [2, 2, 2, 5, 7, 31, 761, 6278897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime31 | exact ecPrime761 | exact ecPrime6278897

private theorem ecPrime680335197504717085451 : Nat.Prime 680335197504717085451 := by
  refine fastPratt 680335197504717085451 2 70 [2, 5, 5, 7, 46867, 41475128555561] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime46867 | exact ecPrime41475128555561

private theorem ecPrime12246033555084907538119 : Nat.Prime 12246033555084907538119 := by
  refine fastPratt 12246033555084907538119 3 74 [2, 3, 3, 680335197504717085451] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime680335197504717085451

private theorem ecPrime64437501931769715654088671053 : Nat.Prime 64437501931769715654088671053 := by
  refine fastPratt 64437501931769715654088671053 2 96 [2, 2, 17, 223, 347, 12246033555084907538119] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime223 | exact ecPrime347 | exact ecPrime12246033555084907538119

private theorem ecPrime10605124067930659802349913481902741 : Nat.Prime 10605124067930659802349913481902741 := by
  refine fastPratt 10605124067930659802349913481902741 2 114 [2, 2, 3, 5, 13, 211, 64437501931769715654088671053] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime211 | exact ecPrime64437501931769715654088671053

public theorem primeLeaf : Nat.Prime 10605124067930659802349913481902741 := ecPrime10605124067930659802349913481902741

end TailCertificate.DNew.P3283F1

public theorem TailCertificate.DNew.prime_10605124067930659802349913481902741 : Nat.Prime 10605124067930659802349913481902741 := TailCertificate.DNew.P3283F1.primeLeaf

#print axioms TailCertificate.DNew.prime_10605124067930659802349913481902741


namespace TailCertificate.DNew.P3283F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime419 : Nat.Prime 419 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime1171 : Nat.Prime 1171 := by norm_num

private theorem ecPrime10588183 : Nat.Prime 10588183 := by
  refine fastPratt 10588183 3 24 [2, 3, 11, 137, 1171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime137 | exact ecPrime1171

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime394637 : Nat.Prime 394637 := by norm_num

private theorem ecPrime108919813 : Nat.Prime 108919813 := by
  refine fastPratt 108919813 5 27 [2, 2, 3, 23, 394637] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime394637

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime3863 : Nat.Prime 3863 := by norm_num

private theorem ecPrime19209285143 : Nat.Prime 19209285143 := by
  refine fastPratt 19209285143 5 35 [2, 101, 103, 239, 3863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime103 | exact ecPrime239 | exact ecPrime3863

private theorem ecPrime38418570287 : Nat.Prime 38418570287 := by
  refine fastPratt 38418570287 5 36 [2, 19209285143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19209285143

private theorem ecPrime62263863931543797534358906568119366864973954878456281926956589 : Nat.Prime 62263863931543797534358906568119366864973954878456281926956589 := by
  refine blsCheck 62263863931543797534358906568119366864973954878456281926956589 55976099675704162014614587855441491003626241816538140308896054 74258049744858301388558416348 32015337567431152388566401113 11291 32015337567431152388566401112 96 [2, 2, 419, 10588183, 108919813, 38418570287] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime419 | exact ecPrime10588183 | exact ecPrime108919813 | exact ecPrime38418570287

public theorem primeLeaf : Nat.Prime 62263863931543797534358906568119366864973954878456281926956589 := ecPrime62263863931543797534358906568119366864973954878456281926956589

end TailCertificate.DNew.P3283F2

public theorem TailCertificate.DNew.prime_62263863931543797534358906568119366864973954878456281926956589 : Nat.Prime 62263863931543797534358906568119366864973954878456281926956589 := TailCertificate.DNew.P3283F2.primeLeaf

#print axioms TailCertificate.DNew.prime_62263863931543797534358906568119366864973954878456281926956589

