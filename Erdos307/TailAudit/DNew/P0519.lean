module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0519F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime4547 : Nat.Prime 4547 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime182639 : Nat.Prime 182639 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime199831 : Nat.Prime 199831 := by norm_num

private theorem ecPrime142279673 : Nat.Prime 142279673 := by
  refine fastPratt 142279673 5 28 [2, 2, 2, 89, 199831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime89 | exact ecPrime199831

private theorem ecPrime2026893741369667 : Nat.Prime 2026893741369667 := by
  refine fastPratt 2026893741369667 2 51 [2, 3, 13, 182639, 142279673] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime182639 | exact ecPrime142279673

private theorem ecPrime2396234318922047720741 : Nat.Prime 2396234318922047720741 := by
  refine fastPratt 2396234318922047720741 2 72 [2, 2, 5, 13, 4547, 2026893741369667] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime4547 | exact ecPrime2026893741369667

public theorem primeLeaf : Nat.Prime 2396234318922047720741 := ecPrime2396234318922047720741

end TailCertificate.DNew.P0519F0

public theorem TailCertificate.DNew.prime_2396234318922047720741 : Nat.Prime 2396234318922047720741 := TailCertificate.DNew.P0519F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2396234318922047720741


namespace TailCertificate.DNew.P0519F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime175229 : Nat.Prime 175229 := by norm_num

private theorem ecPrime2453207 : Nat.Prime 2453207 := by
  refine fastPratt 2453207 5 22 [2, 7, 175229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime175229

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime3643 : Nat.Prime 3643 := by norm_num

private theorem ecPrime46811 : Nat.Prime 46811 := by norm_num

private theorem ecPrime2046389677 : Nat.Prime 2046389677 := by
  refine fastPratt 2046389677 2 31 [2, 2, 3, 3643, 46811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3643 | exact ecPrime46811

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1117 : Nat.Prime 1117 := by norm_num

private theorem ecPrime1471 : Nat.Prime 1471 := by norm_num

private theorem ecPrime217793 : Nat.Prime 217793 := by norm_num

private theorem ecPrime1801 : Nat.Prime 1801 := by norm_num

private theorem ecPrime6181033 : Nat.Prime 6181033 := by
  refine fastPratt 6181033 5 23 [2, 2, 2, 3, 11, 13, 1801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime1801

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime941971 : Nat.Prime 941971 := by norm_num

private theorem ecPrime825166597 : Nat.Prime 825166597 := by
  refine fastPratt 825166597 2 30 [2, 2, 3, 73, 941971] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime941971

private theorem ecPrime2470548791419 : Nat.Prime 2470548791419 := by
  refine fastPratt 2470548791419 2 42 [2, 3, 499, 825166597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime499 | exact ecPrime825166597

private theorem ecPrime99630895247884301986636274832060158186558820654761457823613218120631 : Nat.Prime 99630895247884301986636274832060158186558820654761457823613218120631 := by
  refine blsCheck 99630895247884301986636274832060158186558820654761457823613218120631 4605304886229736494698319945918913748697936204177423374210417613925 7814483850783492796648019231771110 4935033219098883017801001935122323 1 4935033219098883017801001935122322 113 [2, 5, 11, 13, 1117, 1471, 217793, 6181033, 2470548791419] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime13 | exact ecPrime1117 | exact ecPrime1471 | exact ecPrime217793 | exact ecPrime6181033 | exact ecPrime2470548791419

private theorem ecPrime56084923610017194166081044699724836087586889708779474873096471934623642549259225001193589 : Nat.Prime 56084923610017194166081044699724836087586889708779474873096471934623642549259225001193589 := by
  refine fastPratt 56084923610017194166081044699724836087586889708779474873096471934623642549259225001193589 2 295 [2, 2, 17, 17, 97, 2453207, 2046389677, 99630895247884301986636274832060158186558820654761457823613218120631] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime97 | exact ecPrime2453207 | exact ecPrime2046389677 | exact ecPrime99630895247884301986636274832060158186558820654761457823613218120631

public theorem primeLeaf : Nat.Prime 56084923610017194166081044699724836087586889708779474873096471934623642549259225001193589 := ecPrime56084923610017194166081044699724836087586889708779474873096471934623642549259225001193589

end TailCertificate.DNew.P0519F1

public theorem TailCertificate.DNew.prime_56084923610017194166081044699724836087586889708779474873096471934623642549259225001193589 : Nat.Prime 56084923610017194166081044699724836087586889708779474873096471934623642549259225001193589 := TailCertificate.DNew.P0519F1.primeLeaf

#print axioms TailCertificate.DNew.prime_56084923610017194166081044699724836087586889708779474873096471934623642549259225001193589

