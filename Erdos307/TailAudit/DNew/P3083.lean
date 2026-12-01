module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3083F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime23567 : Nat.Prime 23567 := by norm_num

public theorem primeLeaf : Nat.Prime 23567 := ecPrime23567

end TailCertificate.DNew.P3083F0

public theorem TailCertificate.DNew.prime_23567 : Nat.Prime 23567 := TailCertificate.DNew.P3083F0.primeLeaf

#print axioms TailCertificate.DNew.prime_23567


namespace TailCertificate.DNew.P3083F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime336529 : Nat.Prime 336529 := by norm_num

public theorem primeLeaf : Nat.Prime 336529 := ecPrime336529

end TailCertificate.DNew.P3083F1

public theorem TailCertificate.DNew.prime_336529 : Nat.Prime 336529 := TailCertificate.DNew.P3083F1.primeLeaf

#print axioms TailCertificate.DNew.prime_336529


namespace TailCertificate.DNew.P3083F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime2767 : Nat.Prime 2767 := by norm_num

private theorem ecPrime345969079 : Nat.Prime 345969079 := by
  refine fastPratt 345969079 6 29 [2, 3, 7, 13, 229, 2767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime229 | exact ecPrime2767

public theorem primeLeaf : Nat.Prime 345969079 := ecPrime345969079

end TailCertificate.DNew.P3083F2

public theorem TailCertificate.DNew.prime_345969079 : Nat.Prime 345969079 := TailCertificate.DNew.P3083F2.primeLeaf

#print axioms TailCertificate.DNew.prime_345969079


namespace TailCertificate.DNew.P3083F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime18481 : Nat.Prime 18481 := by norm_num

private theorem ecPrime3178733 : Nat.Prime 3178733 := by
  refine fastPratt 3178733 2 22 [2, 2, 43, 18481] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime18481

private theorem ecPrime2364977353 : Nat.Prime 2364977353 := by
  refine fastPratt 2364977353 5 32 [2, 2, 2, 3, 31, 3178733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime3178733

public theorem primeLeaf : Nat.Prime 2364977353 := ecPrime2364977353

end TailCertificate.DNew.P3083F3

public theorem TailCertificate.DNew.prime_2364977353 : Nat.Prime 2364977353 := TailCertificate.DNew.P3083F3.primeLeaf

#print axioms TailCertificate.DNew.prime_2364977353


namespace TailCertificate.DNew.P3083F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime5783 : Nat.Prime 5783 := by norm_num

private theorem ecPrime21430317553 : Nat.Prime 21430317553 := by
  refine fastPratt 21430317553 5 35 [2, 2, 2, 2, 3, 7, 41, 269, 5783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime41 | exact ecPrime269 | exact ecPrime5783

private theorem ecPrime2239373730454137373437833 : Nat.Prime 2239373730454137373437833 := by
  refine blsCheck 2239373730454137373437833 209773859337427916817156 171442540424 32315991969 76 32315991968 38 [2, 2, 2, 21430317553] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime21430317553

public theorem primeLeaf : Nat.Prime 2239373730454137373437833 := ecPrime2239373730454137373437833

end TailCertificate.DNew.P3083F4

public theorem TailCertificate.DNew.prime_2239373730454137373437833 : Nat.Prime 2239373730454137373437833 := TailCertificate.DNew.P3083F4.primeLeaf

#print axioms TailCertificate.DNew.prime_2239373730454137373437833


namespace TailCertificate.DNew.P3083F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3833 : Nat.Prime 3833 := by norm_num

private theorem ecPrime2759761 : Nat.Prime 2759761 := by
  refine fastPratt 2759761 31 22 [2, 2, 2, 2, 3, 3, 5, 3833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime3833

private theorem ecPrime1447 : Nat.Prime 1447 := by norm_num

private theorem ecPrime7253 : Nat.Prime 7253 := by norm_num

private theorem ecPrime12713 : Nat.Prime 12713 := by norm_num

private theorem ecPrime93396864318101 : Nat.Prime 93396864318101 := by
  refine fastPratt 93396864318101 2 47 [2, 2, 5, 5, 7, 1447, 7253, 12713] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime1447 | exact ecPrime7253 | exact ecPrime12713

private theorem ecPrime25217153365887271 : Nat.Prime 25217153365887271 := by
  refine fastPratt 25217153365887271 6 55 [2, 3, 3, 3, 5, 93396864318101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime93396864318101

private theorem ecPrime2632677460319733230513625242514117615216967067207997627023 : Nat.Prime 2632677460319733230513625242514117615216967067207997627023 := by
  refine blsCheck 2632677460319733230513625242514117615216967067207997627023 2339540608951206563540176566470584281796935287318145591742 981126574468960945879652638 920863240297096642244690277 2734 920863240297096642244690276 90 [2, 7, 19, 53, 2759761, 25217153365887271] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime53 | exact ecPrime2759761 | exact ecPrime25217153365887271

public theorem primeLeaf : Nat.Prime 2632677460319733230513625242514117615216967067207997627023 := ecPrime2632677460319733230513625242514117615216967067207997627023

end TailCertificate.DNew.P3083F5

public theorem TailCertificate.DNew.prime_2632677460319733230513625242514117615216967067207997627023 : Nat.Prime 2632677460319733230513625242514117615216967067207997627023 := TailCertificate.DNew.P3083F5.primeLeaf

#print axioms TailCertificate.DNew.prime_2632677460319733230513625242514117615216967067207997627023

