module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3656F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime18979 : Nat.Prime 18979 := by norm_num

public theorem primeLeaf : Nat.Prime 18979 := ecPrime18979

end TailCertificate.DNew.P3656F0

public theorem TailCertificate.DNew.prime_18979 : Nat.Prime 18979 := TailCertificate.DNew.P3656F0.primeLeaf

#print axioms TailCertificate.DNew.prime_18979


namespace TailCertificate.DNew.P3656F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime666467 : Nat.Prime 666467 := by norm_num

public theorem primeLeaf : Nat.Prime 666467 := ecPrime666467

end TailCertificate.DNew.P3656F1

public theorem TailCertificate.DNew.prime_666467 : Nat.Prime 666467 := TailCertificate.DNew.P3656F1.primeLeaf

#print axioms TailCertificate.DNew.prime_666467


namespace TailCertificate.DNew.P3656F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime6607 : Nat.Prime 6607 := by norm_num

private theorem ecPrime2219953 : Nat.Prime 2219953 := by
  refine fastPratt 2219953 5 22 [2, 2, 2, 2, 3, 7, 6607] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime6607

private theorem ecPrime35519249 : Nat.Prime 35519249 := by
  refine fastPratt 35519249 3 26 [2, 2, 2, 2, 2219953] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2219953

public theorem primeLeaf : Nat.Prime 35519249 := ecPrime35519249

end TailCertificate.DNew.P3656F2

public theorem TailCertificate.DNew.prime_35519249 : Nat.Prime 35519249 := TailCertificate.DNew.P3656F2.primeLeaf

#print axioms TailCertificate.DNew.prime_35519249


namespace TailCertificate.DNew.P3656F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime50363 : Nat.Prime 50363 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime8028193 : Nat.Prime 8028193 := by
  refine fastPratt 8028193 5 23 [2, 2, 2, 2, 2, 3, 241, 347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime241 | exact ecPrime347

private theorem ecPrime240845791 : Nat.Prime 240845791 := by
  refine fastPratt 240845791 3 28 [2, 3, 5, 8028193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime8028193

private theorem ecPrime248519443813123090406847791623 : Nat.Prime 248519443813123090406847791623 := by
  refine partialOrder 248519443813123090406847791623 204920284077729591915822418545 800561293760778 50 [2, 3, 11, 50363, 240845791] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime50363 | exact ecPrime240845791

private theorem ecPrime41121518289982225277259476688691319 : Nat.Prime 41121518289982225277259476688691319 := by
  refine fastPratt 41121518289982225277259476688691319 7 115 [2, 7, 53, 223, 248519443813123090406847791623] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime53 | exact ecPrime223 | exact ecPrime248519443813123090406847791623

public theorem primeLeaf : Nat.Prime 41121518289982225277259476688691319 := ecPrime41121518289982225277259476688691319

end TailCertificate.DNew.P3656F3

public theorem TailCertificate.DNew.prime_41121518289982225277259476688691319 : Nat.Prime 41121518289982225277259476688691319 := TailCertificate.DNew.P3656F3.primeLeaf

#print axioms TailCertificate.DNew.prime_41121518289982225277259476688691319


namespace TailCertificate.DNew.P3656F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime3217 : Nat.Prime 3217 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime16703 : Nat.Prime 16703 := by norm_num

private theorem ecPrime9854771 : Nat.Prime 9854771 := by
  refine fastPratt 9854771 2 24 [2, 5, 59, 16703] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime59 | exact ecPrime16703

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime11251 : Nat.Prime 11251 := by norm_num

private theorem ecPrime83032381 : Nat.Prime 83032381 := by
  refine fastPratt 83032381 6 27 [2, 2, 3, 3, 5, 41, 11251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime41 | exact ecPrime11251

private theorem ecPrime31270332743643174244395562240138986547782230110693483604645563 : Nat.Prime 31270332743643174244395562240138986547782230110693483604645563 := by
  refine blsCheck 31270332743643174244395562240138986547782230110693483604645563 27080707778517315418255076912591913837307437443991708075138770 3320610102190075661753886 415204082701098777295301 2835938006281 415204082701098777295300 82 [2, 3, 3, 11, 23, 277, 3217, 9854771, 83032381] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime23 | exact ecPrime277 | exact ecPrime3217 | exact ecPrime9854771 | exact ecPrime83032381

public theorem primeLeaf : Nat.Prime 31270332743643174244395562240138986547782230110693483604645563 := ecPrime31270332743643174244395562240138986547782230110693483604645563

end TailCertificate.DNew.P3656F4

public theorem TailCertificate.DNew.prime_31270332743643174244395562240138986547782230110693483604645563 : Nat.Prime 31270332743643174244395562240138986547782230110693483604645563 := TailCertificate.DNew.P3656F4.primeLeaf

#print axioms TailCertificate.DNew.prime_31270332743643174244395562240138986547782230110693483604645563

