module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0861F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime89563 : Nat.Prime 89563 := by norm_num

public theorem primeLeaf : Nat.Prime 89563 := ecPrime89563

end TailCertificate.DNew.P0861F0

public theorem TailCertificate.DNew.prime_89563 : Nat.Prime 89563 := TailCertificate.DNew.P0861F0.primeLeaf

#print axioms TailCertificate.DNew.prime_89563


namespace TailCertificate.DNew.P0861F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime269680951 : Nat.Prime 269680951 := by
  refine fastPratt 269680951 3 29 [2, 3, 3, 5, 5, 7, 11, 43, 181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime43 | exact ecPrime181

private theorem ecPrime374035800704924169672907 : Nat.Prime 374035800704924169672907 := by
  refine blsCheck 374035800704924169672907 340116982290770068314480 69577685358 18319373741 77 18319373740 37 [2, 3, 43, 269680951] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime269680951

public theorem primeLeaf : Nat.Prime 374035800704924169672907 := ecPrime374035800704924169672907

end TailCertificate.DNew.P0861F1

public theorem TailCertificate.DNew.prime_374035800704924169672907 : Nat.Prime 374035800704924169672907 := TailCertificate.DNew.P0861F1.primeLeaf

#print axioms TailCertificate.DNew.prime_374035800704924169672907


namespace TailCertificate.DNew.P0861F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime9643 : Nat.Prime 9643 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime293 : Nat.Prime 293 := by norm_num

private theorem ecPrime52631 : Nat.Prime 52631 := by norm_num

private theorem ecPrime8974953907 : Nat.Prime 8974953907 := by
  refine fastPratt 8974953907 5 34 [2, 3, 97, 293, 52631] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime293 | exact ecPrime52631

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime17989 : Nat.Prime 17989 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime1063 : Nat.Prime 1063 := by norm_num

private theorem ecPrime25344047 : Nat.Prime 25344047 := by
  refine fastPratt 25344047 7 25 [2, 7, 13, 131, 1063] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime131 | exact ecPrime1063

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime167107 : Nat.Prime 167107 := by norm_num

private theorem ecPrime93245707 : Nat.Prime 93245707 := by
  refine fastPratt 93245707 3 27 [2, 3, 3, 31, 167107] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime167107

private theorem ecPrime5476676298504321637664974744867652206161969539095082944836425611 : Nat.Prime 5476676298504321637664974744867652206161969539095082944836425611 := by
  refine blsCheck 5476676298504321637664974744867652206161969539095082944836425611 5377104082100942587119414737550258203422602957338053504398859783 246144647876555822154990 70303787299124688077789 90393307700404085 70303787299124688077788 78 [2, 3, 5, 193, 17989, 25344047, 93245707] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime193 | exact ecPrime17989 | exact ecPrime25344047 | exact ecPrime93245707

private theorem ecPrime294537842793414383812861018881784048560901129431580662881434530484364230612562629133 : Nat.Prime 294537842793414383812861018881784048560901129431580662881434530484364230612562629133 := by
  refine fastPratt 294537842793414383812861018881784048560901129431580662881434530484364230612562629133 2 278 [2, 2, 11, 29, 487, 9643, 8974953907, 5476676298504321637664974744867652206161969539095082944836425611] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime29 | exact ecPrime487 | exact ecPrime9643 | exact ecPrime8974953907 | exact ecPrime5476676298504321637664974744867652206161969539095082944836425611

private theorem ecPrime19439497624365349331648827246197747205019474542484323750174679011968039220429133522779 : Nat.Prime 19439497624365349331648827246197747205019474542484323750174679011968039220429133522779 := by
  refine fastPratt 19439497624365349331648827246197747205019474542484323750174679011968039220429133522779 3 284 [2, 3, 11, 294537842793414383812861018881784048560901129431580662881434530484364230612562629133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime294537842793414383812861018881784048560901129431580662881434530484364230612562629133

public theorem primeLeaf : Nat.Prime 19439497624365349331648827246197747205019474542484323750174679011968039220429133522779 := ecPrime19439497624365349331648827246197747205019474542484323750174679011968039220429133522779

end TailCertificate.DNew.P0861F2

public theorem TailCertificate.DNew.prime_19439497624365349331648827246197747205019474542484323750174679011968039220429133522779 : Nat.Prime 19439497624365349331648827246197747205019474542484323750174679011968039220429133522779 := TailCertificate.DNew.P0861F2.primeLeaf

#print axioms TailCertificate.DNew.prime_19439497624365349331648827246197747205019474542484323750174679011968039220429133522779

