module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2051F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime883 : Nat.Prime 883 := by norm_num

private theorem ecPrime1992049 : Nat.Prime 1992049 := by
  refine fastPratt 1992049 13 21 [2, 2, 2, 2, 3, 47, 883] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime883

public theorem primeLeaf : Nat.Prime 1992049 := ecPrime1992049

end TailCertificate.DNew.P2051F0

public theorem TailCertificate.DNew.prime_1992049 : Nat.Prime 1992049 := TailCertificate.DNew.P2051F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1992049


namespace TailCertificate.DNew.P2051F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime21787 : Nat.Prime 21787 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime10219399 : Nat.Prime 10219399 := by
  refine fastPratt 10219399 11 24 [2, 3, 7, 31, 47, 167] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime31 | exact ecPrime47 | exact ecPrime167

private theorem ecPrime2234515861786469 : Nat.Prime 2234515861786469 := by
  refine fastPratt 2234515861786469 2 51 [2, 2, 13, 193, 21787, 10219399] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime193 | exact ecPrime21787 | exact ecPrime10219399

public theorem primeLeaf : Nat.Prime 2234515861786469 := ecPrime2234515861786469

end TailCertificate.DNew.P2051F1

public theorem TailCertificate.DNew.prime_2234515861786469 : Nat.Prime 2234515861786469 := TailCertificate.DNew.P2051F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2234515861786469


namespace TailCertificate.DNew.P2051F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime881 : Nat.Prime 881 := by norm_num

private theorem ecPrime85819 : Nat.Prime 85819 := by norm_num

private theorem ecPrime17850353 : Nat.Prime 17850353 := by
  refine fastPratt 17850353 3 25 [2, 2, 2, 2, 13, 85819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime85819

private theorem ecPrime9450038854625617 : Nat.Prime 9450038854625617 := by
  refine fastPratt 9450038854625617 5 54 [2, 2, 2, 2, 3, 3, 3, 13, 107, 881, 17850353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime107 | exact ecPrime881 | exact ecPrime17850353

public theorem primeLeaf : Nat.Prime 9450038854625617 := ecPrime9450038854625617

end TailCertificate.DNew.P2051F2

public theorem TailCertificate.DNew.prime_9450038854625617 : Nat.Prime 9450038854625617 := TailCertificate.DNew.P2051F2.primeLeaf

#print axioms TailCertificate.DNew.prime_9450038854625617


namespace TailCertificate.DNew.P2051F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime513943 : Nat.Prime 513943 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime941 : Nat.Prime 941 := by norm_num

private theorem ecPrime2753 : Nat.Prime 2753 := by norm_num

private theorem ecPrime31086877 : Nat.Prime 31086877 := by
  refine fastPratt 31086877 2 25 [2, 2, 3, 941, 2753] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime941 | exact ecPrime2753

private theorem ecPrime4958050846169944336452271001446283 : Nat.Prime 4958050846169944336452271001446283 := by
  refine blsCheck 4958050846169944336452271001446283 2454664477029022090347537763048443 1693549579557166 1155240972462979 1728 1155240972462978 51 [2, 53, 513943, 31086877] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime513943 | exact ecPrime31086877

public theorem primeLeaf : Nat.Prime 4958050846169944336452271001446283 := ecPrime4958050846169944336452271001446283

end TailCertificate.DNew.P2051F3

public theorem TailCertificate.DNew.prime_4958050846169944336452271001446283 : Nat.Prime 4958050846169944336452271001446283 := TailCertificate.DNew.P2051F3.primeLeaf

#print axioms TailCertificate.DNew.prime_4958050846169944336452271001446283


namespace TailCertificate.DNew.P2051F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime94057 : Nat.Prime 94057 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime373969 : Nat.Prime 373969 := by norm_num

private theorem ecPrime118922143 : Nat.Prime 118922143 := by
  refine fastPratt 118922143 3 27 [2, 3, 53, 373969] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime373969

private theorem ecPrime900125268031291 : Nat.Prime 900125268031291 := by
  refine fastPratt 900125268031291 2 50 [2, 3, 5, 7, 7, 19, 271, 118922143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime19 | exact ecPrime271 | exact ecPrime118922143

private theorem ecPrime3345424327670301153479781011555020116194323 : Nat.Prime 3345424327670301153479781011555020116194323 := by
  refine blsCheck 3345424327670301153479781011555020116194323 3059007386604150085376330121428921067382667 507978494011314825522 490017837504584874137 12 490017837504584874136 69 [2, 3, 94057, 900125268031291] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime94057 | exact ecPrime900125268031291

public theorem primeLeaf : Nat.Prime 3345424327670301153479781011555020116194323 := ecPrime3345424327670301153479781011555020116194323

end TailCertificate.DNew.P2051F4

public theorem TailCertificate.DNew.prime_3345424327670301153479781011555020116194323 : Nat.Prime 3345424327670301153479781011555020116194323 := TailCertificate.DNew.P2051F4.primeLeaf

#print axioms TailCertificate.DNew.prime_3345424327670301153479781011555020116194323

