module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2701F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime4099 : Nat.Prime 4099 := by norm_num

public theorem primeLeaf : Nat.Prime 4099 := ecPrime4099

end TailCertificate.DNew.P2701F0

public theorem TailCertificate.DNew.prime_4099 : Nat.Prime 4099 := TailCertificate.DNew.P2701F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4099


namespace TailCertificate.DNew.P2701F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime21067 : Nat.Prime 21067 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11497 : Nat.Prime 11497 := by norm_num

private theorem ecPrime36215551 : Nat.Prime 36215551 := by
  refine fastPratt 36215551 12 26 [2, 3, 3, 5, 5, 7, 11497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11497

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime10859 : Nat.Prime 10859 := by norm_num

private theorem ecPrime4430473 : Nat.Prime 4430473 := by
  refine fastPratt 4430473 7 23 [2, 2, 2, 3, 17, 10859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime10859

private theorem ecPrime127757119429 : Nat.Prime 127757119429 := by
  refine fastPratt 127757119429 6 37 [2, 2, 3, 3, 3, 3, 89, 4430473] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime89 | exact ecPrime4430473

private theorem ecPrime18713783290039763377158569272153939680843936496718279 : Nat.Prime 18713783290039763377158569272153939680843936496718279 := by
  refine blsCheck 18713783290039763377158569272153939680843936496718279 14729259028105953426741507069752831952369939141204582 194945358379905097328786 25156686564308828969603 492420 25156686564308828969602 78 [2, 21067, 36215551, 127757119429] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime21067 | exact ecPrime36215551 | exact ecPrime127757119429

public theorem primeLeaf : Nat.Prime 18713783290039763377158569272153939680843936496718279 := ecPrime18713783290039763377158569272153939680843936496718279

end TailCertificate.DNew.P2701F1

public theorem TailCertificate.DNew.prime_18713783290039763377158569272153939680843936496718279 : Nat.Prime 18713783290039763377158569272153939680843936496718279 := TailCertificate.DNew.P2701F1.primeLeaf

#print axioms TailCertificate.DNew.prime_18713783290039763377158569272153939680843936496718279


namespace TailCertificate.DNew.P2701F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3119 : Nat.Prime 3119 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime349 : Nat.Prime 349 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime1579969 : Nat.Prime 1579969 := by
  refine fastPratt 1579969 11 21 [2, 2, 2, 2, 2, 2, 3, 3, 13, 211] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime211

private theorem ecPrime147777660509 : Nat.Prime 147777660509 := by
  refine fastPratt 147777660509 2 38 [2, 2, 67, 349, 1579969] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime349 | exact ecPrime1579969

private theorem ecPrime859 : Nat.Prime 859 := by norm_num

private theorem ecPrime359663 : Nat.Prime 359663 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime14341 : Nat.Prime 14341 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime23917 : Nat.Prime 23917 := by norm_num

private theorem ecPrime76211137829 : Nat.Prime 76211137829 := by
  refine fastPratt 76211137829 2 37 [2, 2, 7, 317, 359, 23917] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime317 | exact ecPrime359 | exact ecPrime23917

private theorem ecPrime2041619256767427053 : Nat.Prime 2041619256767427053 := by
  refine fastPratt 2041619256767427053 2 61 [2, 2, 467, 14341, 76211137829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime467 | exact ecPrime14341 | exact ecPrime76211137829

private theorem ecPrime6550172859090104021063552897 : Nat.Prime 6550172859090104021063552897 := by
  refine fastPratt 6550172859090104021063552897 3 93 [2, 2, 2, 2, 2, 2, 2, 7, 7, 29, 31, 569, 2041619256767427053] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime29 | exact ecPrime31 | exact ecPrime569 | exact ecPrime2041619256767427053

private theorem ecPrime24284151495063069442696362688619972989 : Nat.Prime 24284151495063069442696362688619972989 := by
  refine fastPratt 24284151495063069442696362688619972989 2 125 [2, 2, 3, 859, 359663, 6550172859090104021063552897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime859 | exact ecPrime359663 | exact ecPrime6550172859090104021063552897

private theorem ecPrime1007371371825959872477565831380672008864574243906174711 : Nat.Prime 1007371371825959872477565831380672008864574243906174711 := by
  refine fastPratt 1007371371825959872477565831380672008864574243906174711 6 180 [2, 3, 3, 5, 3119, 147777660509, 24284151495063069442696362688619972989] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime3119 | exact ecPrime147777660509 | exact ecPrime24284151495063069442696362688619972989

public theorem primeLeaf : Nat.Prime 1007371371825959872477565831380672008864574243906174711 := ecPrime1007371371825959872477565831380672008864574243906174711

end TailCertificate.DNew.P2701F2

public theorem TailCertificate.DNew.prime_1007371371825959872477565831380672008864574243906174711 : Nat.Prime 1007371371825959872477565831380672008864574243906174711 := TailCertificate.DNew.P2701F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1007371371825959872477565831380672008864574243906174711

