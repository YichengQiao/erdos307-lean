module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0074F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime318211 : Nat.Prime 318211 := by norm_num

private theorem ecPrime24184037 : Nat.Prime 24184037 := by
  refine fastPratt 24184037 2 25 [2, 2, 19, 318211] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime318211

public theorem primeLeaf : Nat.Prime 24184037 := ecPrime24184037

end TailCertificate.DNew.P0074F0

public theorem TailCertificate.DNew.prime_24184037 : Nat.Prime 24184037 := TailCertificate.DNew.P0074F0.primeLeaf

#print axioms TailCertificate.DNew.prime_24184037


namespace TailCertificate.DNew.P0074F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime8963 : Nat.Prime 8963 := by norm_num

private theorem ecPrime58211 : Nat.Prime 58211 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime1051 : Nat.Prime 1051 := by norm_num

private theorem ecPrime57605311 : Nat.Prime 57605311 := by
  refine fastPratt 57605311 7 26 [2, 3, 3, 3, 5, 7, 29, 1051] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime29 | exact ecPrime1051

private theorem ecPrime153123557434651 : Nat.Prime 153123557434651 := by
  refine fastPratt 153123557434651 2 48 [2, 3, 3, 3, 5, 5, 11, 179, 57605311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime179 | exact ecPrime57605311

private theorem ecPrime7349930756863249 : Nat.Prime 7349930756863249 := by
  refine fastPratt 7349930756863249 31 53 [2, 2, 2, 2, 3, 153123557434651] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime153123557434651

private theorem ecPrime161698476650991479 : Nat.Prime 161698476650991479 := by
  refine fastPratt 161698476650991479 11 58 [2, 11, 7349930756863249] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime7349930756863249

private theorem ecPrime89174905797061227415129260162577 : Nat.Prime 89174905797061227415129260162577 := by
  refine fastPratt 89174905797061227415129260162577 5 107 [2, 2, 2, 2, 3, 19, 19, 61, 8963, 58211, 161698476650991479] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime61 | exact ecPrime8963 | exact ecPrime58211 | exact ecPrime161698476650991479

public theorem primeLeaf : Nat.Prime 89174905797061227415129260162577 := ecPrime89174905797061227415129260162577

end TailCertificate.DNew.P0074F1

public theorem TailCertificate.DNew.prime_89174905797061227415129260162577 : Nat.Prime 89174905797061227415129260162577 := TailCertificate.DNew.P0074F1.primeLeaf

#print axioms TailCertificate.DNew.prime_89174905797061227415129260162577


namespace TailCertificate.DNew.P0074F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime9467 : Nat.Prime 9467 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime351587 : Nat.Prime 351587 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime727 : Nat.Prime 727 := by norm_num

private theorem ecPrime17487259 : Nat.Prime 17487259 := by
  refine fastPratt 17487259 3 25 [2, 3, 19, 211, 727] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime211 | exact ecPrime727

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime3637 : Nat.Prime 3637 := by norm_num

private theorem ecPrime100395749 : Nat.Prime 100395749 := by
  refine fastPratt 100395749 2 27 [2, 2, 67, 103, 3637] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime103 | exact ecPrime3637

private theorem ecPrime200791499 : Nat.Prime 200791499 := by
  refine fastPratt 200791499 2 28 [2, 100395749] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime100395749

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime5471 : Nat.Prime 5471 := by norm_num

private theorem ecPrime6689 : Nat.Prime 6689 := by norm_num

private theorem ecPrime146382077 : Nat.Prime 146382077 := by
  refine fastPratt 146382077 2 28 [2, 2, 5471, 6689] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5471 | exact ecPrime6689

private theorem ecPrime111835906829 : Nat.Prime 111835906829 := by
  refine fastPratt 111835906829 2 37 [2, 2, 191, 146382077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime191 | exact ecPrime146382077

private theorem ecPrime246372170720430718718818444900421909020220729 : Nat.Prime 246372170720430718718818444900421909020220729 := by
  refine blsCheck 246372170720430718718818444900421909020220729 157034793681348819640587168676189601481934496 179645594993753973368 20049933277238081209 7634 20049933277238081208 68 [2, 2, 2, 200791499, 111835906829] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime200791499 | exact ecPrime111835906829

private theorem ecPrime231161406557345358243690535412798413640705061358200084555465004297 : Nat.Prime 231161406557345358243690535412798413640705061358200084555465004297 := by
  refine fastPratt 231161406557345358243690535412798413640705061358200084555465004297 5 218 [2, 2, 2, 3, 13, 71, 83, 83, 351587, 17487259, 246372170720430718718818444900421909020220729] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime71 | exact ecPrime83 | exact ecPrime351587 | exact ecPrime17487259 | exact ecPrime246372170720430718718818444900421909020220729

private theorem ecPrime349243182865760264974207804261387792526090909956351063035253477384131804013 : Nat.Prime 349243182865760264974207804261387792526090909956351063035253477384131804013 := by
  refine fastPratt 349243182865760264974207804261387792526090909956351063035253477384131804013 5 248 [2, 2, 3, 3, 11, 13, 31, 9467, 231161406557345358243690535412798413640705061358200084555465004297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime31 | exact ecPrime9467 | exact ecPrime231161406557345358243690535412798413640705061358200084555465004297

public theorem primeLeaf : Nat.Prime 349243182865760264974207804261387792526090909956351063035253477384131804013 := ecPrime349243182865760264974207804261387792526090909956351063035253477384131804013

end TailCertificate.DNew.P0074F2

public theorem TailCertificate.DNew.prime_349243182865760264974207804261387792526090909956351063035253477384131804013 : Nat.Prime 349243182865760264974207804261387792526090909956351063035253477384131804013 := TailCertificate.DNew.P0074F2.primeLeaf

#print axioms TailCertificate.DNew.prime_349243182865760264974207804261387792526090909956351063035253477384131804013

