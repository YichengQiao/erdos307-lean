module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2582F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime1193 : Nat.Prime 1193 := by norm_num

private theorem ecPrime4297 : Nat.Prime 4297 := by norm_num

private theorem ecPrime1732696499 : Nat.Prime 1732696499 := by
  refine fastPratt 1732696499 2 31 [2, 13, 13, 1193, 4297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime1193 | exact ecPrime4297

private theorem ecPrime484777248364546491902749657 : Nat.Prime 484777248364546491902749657 := by
  refine partialOrder 484777248364546491902749657 453102456400917315023262302 140015738691192 47 [2, 2, 2, 3, 7, 13, 37, 1732696499] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime37 | exact ecPrime1732696499

public theorem primeLeaf : Nat.Prime 484777248364546491902749657 := ecPrime484777248364546491902749657

end TailCertificate.DNew.P2582F0

public theorem TailCertificate.DNew.prime_484777248364546491902749657 : Nat.Prime 484777248364546491902749657 := TailCertificate.DNew.P2582F0.primeLeaf

#print axioms TailCertificate.DNew.prime_484777248364546491902749657


namespace TailCertificate.DNew.P2582F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime1579 : Nat.Prime 1579 := by norm_num

private theorem ecPrime7541 : Nat.Prime 7541 := by norm_num

private theorem ecPrime16598691167 : Nat.Prime 16598691167 := by
  refine fastPratt 16598691167 5 34 [2, 17, 41, 1579, 7541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime41 | exact ecPrime1579 | exact ecPrime7541

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime81883 : Nat.Prime 81883 := by norm_num

private theorem ecPrime103332251851 : Nat.Prime 103332251851 := by
  refine fastPratt 103332251851 2 37 [2, 3, 5, 5, 47, 179, 81883] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime47 | exact ecPrime179 | exact ecPrime81883

private theorem ecPrime2903 : Nat.Prime 2903 := by norm_num

private theorem ecPrime13033 : Nat.Prime 13033 := by norm_num

private theorem ecPrime37897 : Nat.Prime 37897 := by norm_num

private theorem ecPrime80294221151369 : Nat.Prime 80294221151369 := by
  refine fastPratt 80294221151369 3 47 [2, 2, 2, 7, 2903, 13033, 37897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime2903 | exact ecPrime13033 | exact ecPrime37897

private theorem ecPrime1367571076505723102307164596077515861130445413851050816942436715534172917801371303782981 : Nat.Prime 1367571076505723102307164596077515861130445413851050816942436715534172917801371303782981 := by
  refine blsCheck 1367571076505723102307164596077515861130445413851050816942436715534172917801371303782981 879525844299045528230269024339128294720645890672285686604849128252743842656518781677893 2225239671524402579474894315257229625502860 406336493506383331436310823416784897716683 276 406336493506383331436310823416784897716682 141 [2, 2, 3, 5, 7, 17, 31, 73, 16598691167, 103332251851, 80294221151369] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime17 | exact ecPrime31 | exact ecPrime73 | exact ecPrime16598691167 | exact ecPrime103332251851 | exact ecPrime80294221151369

public theorem primeLeaf : Nat.Prime 1367571076505723102307164596077515861130445413851050816942436715534172917801371303782981 := ecPrime1367571076505723102307164596077515861130445413851050816942436715534172917801371303782981

end TailCertificate.DNew.P2582F1

public theorem TailCertificate.DNew.prime_1367571076505723102307164596077515861130445413851050816942436715534172917801371303782981 : Nat.Prime 1367571076505723102307164596077515861130445413851050816942436715534172917801371303782981 := TailCertificate.DNew.P2582F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1367571076505723102307164596077515861130445413851050816942436715534172917801371303782981

