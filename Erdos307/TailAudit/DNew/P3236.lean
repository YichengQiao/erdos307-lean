module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3236F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime1259 : Nat.Prime 1259 := by norm_num

private theorem ecPrime7499 : Nat.Prime 7499 := by norm_num

private theorem ecPrime10819662187 : Nat.Prime 10819662187 := by
  refine fastPratt 10819662187 5 34 [2, 3, 191, 1259, 7499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime191 | exact ecPrime1259 | exact ecPrime7499

public theorem primeLeaf : Nat.Prime 10819662187 := ecPrime10819662187

end TailCertificate.DNew.P3236F0

public theorem TailCertificate.DNew.prime_10819662187 : Nat.Prime 10819662187 := TailCertificate.DNew.P3236F0.primeLeaf

#print axioms TailCertificate.DNew.prime_10819662187


namespace TailCertificate.DNew.P3236F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime2339 : Nat.Prime 2339 := by norm_num

private theorem ecPrime32675831 : Nat.Prime 32675831 := by
  refine fastPratt 32675831 11 25 [2, 5, 11, 127, 2339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime127 | exact ecPrime2339

private theorem ecPrime588164959 : Nat.Prime 588164959 := by
  refine fastPratt 588164959 3 30 [2, 3, 3, 32675831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime32675831

private theorem ecPrime31456238337239 : Nat.Prime 31456238337239 := by
  refine fastPratt 31456238337239 7 45 [2, 11, 11, 13, 17, 588164959] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime17 | exact ecPrime588164959

public theorem primeLeaf : Nat.Prime 31456238337239 := ecPrime31456238337239

end TailCertificate.DNew.P3236F1

public theorem TailCertificate.DNew.prime_31456238337239 : Nat.Prime 31456238337239 := TailCertificate.DNew.P3236F1.primeLeaf

#print axioms TailCertificate.DNew.prime_31456238337239


namespace TailCertificate.DNew.P3236F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime10499 : Nat.Prime 10499 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime522281 : Nat.Prime 522281 := by norm_num

private theorem ecPrime13140589961 : Nat.Prime 13140589961 := by
  refine fastPratt 13140589961 3 34 [2, 2, 2, 5, 17, 37, 522281] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime37 | exact ecPrime522281

private theorem ecPrime1379630540005391 : Nat.Prime 1379630540005391 := by
  refine fastPratt 1379630540005391 7 51 [2, 5, 10499, 13140589961] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime10499 | exact ecPrime13140589961

public theorem primeLeaf : Nat.Prime 1379630540005391 := ecPrime1379630540005391

end TailCertificate.DNew.P3236F2

public theorem TailCertificate.DNew.prime_1379630540005391 : Nat.Prime 1379630540005391 := TailCertificate.DNew.P3236F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1379630540005391


namespace TailCertificate.DNew.P3236F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime1699 : Nat.Prime 1699 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1069 : Nat.Prime 1069 := by norm_num

private theorem ecPrime104287 : Nat.Prime 104287 := by norm_num

private theorem ecPrime408173 : Nat.Prime 408173 := by norm_num

private theorem ecPrime33673159910200061 : Nat.Prime 33673159910200061 := by
  refine fastPratt 33673159910200061 7 55 [2, 2, 5, 37, 1069, 104287, 408173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime1069 | exact ecPrime104287 | exact ecPrime408173

private theorem ecPrime22307 : Nat.Prime 22307 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime6907 : Nat.Prime 6907 := by norm_num

private theorem ecPrime6741233 : Nat.Prime 6741233 := by
  refine fastPratt 6741233 3 23 [2, 2, 2, 2, 61, 6907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime6907

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime14683 : Nat.Prime 14683 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime84967 : Nat.Prime 84967 := by norm_num

private theorem ecPrime18182939 : Nat.Prime 18182939 := by
  refine fastPratt 18182939 2 25 [2, 107, 84967] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime107 | exact ecPrime84967

private theorem ecPrime218195269 : Nat.Prime 218195269 := by
  refine fastPratt 218195269 7 28 [2, 2, 3, 18182939] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime18182939

private theorem ecPrime3942518058110073224920432379234093387 : Nat.Prime 3942518058110073224920432379234093387 := by
  refine blsCheck 3942518058110073224920432379234093387 2693754916557817604398004536937087397 877830550915198 428490278297819 5116256 428490278297818 50 [2, 137, 14683, 218195269] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime137 | exact ecPrime14683 | exact ecPrime218195269

private theorem ecPrime3557176765693135244503018004809218099940153778983 : Nat.Prime 3557176765693135244503018004809218099940153778983 := by
  refine fastPratt 3557176765693135244503018004809218099940153778983 11 162 [2, 3, 22307, 6741233, 3942518058110073224920432379234093387] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime22307 | exact ecPrime6741233 | exact ecPrime3942518058110073224920432379234093387

private theorem ecPrime90357804245278402671700544608387950545186800067024886374683674678096829 : Nat.Prime 90357804245278402671700544608387950545186800067024886374683674678096829 := by
  refine fastPratt 90357804245278402671700544608387950545186800067024886374683674678096829 2 236 [2, 2, 3, 37, 1699, 33673159910200061, 3557176765693135244503018004809218099940153778983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime1699 | exact ecPrime33673159910200061 | exact ecPrime3557176765693135244503018004809218099940153778983

public theorem primeLeaf : Nat.Prime 90357804245278402671700544608387950545186800067024886374683674678096829 := ecPrime90357804245278402671700544608387950545186800067024886374683674678096829

end TailCertificate.DNew.P3236F3

public theorem TailCertificate.DNew.prime_90357804245278402671700544608387950545186800067024886374683674678096829 : Nat.Prime 90357804245278402671700544608387950545186800067024886374683674678096829 := TailCertificate.DNew.P3236F3.primeLeaf

#print axioms TailCertificate.DNew.prime_90357804245278402671700544608387950545186800067024886374683674678096829

