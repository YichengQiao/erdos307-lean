module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0526F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime9257 : Nat.Prime 9257 := by norm_num

private theorem ecPrime35251 : Nat.Prime 35251 := by norm_num

private theorem ecPrime131617 : Nat.Prime 131617 := by norm_num

private theorem ecPrime45440108586096503 : Nat.Prime 45440108586096503 := by
  refine fastPratt 45440108586096503 5 56 [2, 23, 23, 9257, 35251, 131617] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime9257 | exact ecPrime35251 | exact ecPrime131617

public theorem primeLeaf : Nat.Prime 45440108586096503 := ecPrime45440108586096503

end TailCertificate.DNew.P0526F0

public theorem TailCertificate.DNew.prime_45440108586096503 : Nat.Prime 45440108586096503 := TailCertificate.DNew.P0526F0.primeLeaf

#print axioms TailCertificate.DNew.prime_45440108586096503


namespace TailCertificate.DNew.P0526F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime27281 : Nat.Prime 27281 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime324587 : Nat.Prime 324587 := by norm_num

private theorem ecPrime53232269 : Nat.Prime 53232269 := by
  refine fastPratt 53232269 2 26 [2, 2, 41, 324587] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime324587

private theorem ecPrime6465325870182229 : Nat.Prime 6465325870182229 := by
  refine fastPratt 6465325870182229 2 53 [2, 2, 3, 7, 53, 27281, 53232269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime53 | exact ecPrime27281 | exact ecPrime53232269

private theorem ecPrime858349593177133086499 : Nat.Prime 858349593177133086499 := by
  refine fastPratt 858349593177133086499 3 70 [2, 3, 7, 29, 109, 6465325870182229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime29 | exact ecPrime109 | exact ecPrime6465325870182229

private theorem ecPrime195703707244386343721773 : Nat.Prime 195703707244386343721773 := by
  refine fastPratt 195703707244386343721773 2 78 [2, 2, 3, 19, 858349593177133086499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime858349593177133086499

public theorem primeLeaf : Nat.Prime 195703707244386343721773 := ecPrime195703707244386343721773

end TailCertificate.DNew.P0526F1

public theorem TailCertificate.DNew.prime_195703707244386343721773 : Nat.Prime 195703707244386343721773 := TailCertificate.DNew.P0526F1.primeLeaf

#print axioms TailCertificate.DNew.prime_195703707244386343721773


namespace TailCertificate.DNew.P0526F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime617 : Nat.Prime 617 := by norm_num

private theorem ecPrime245593 : Nat.Prime 245593 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime491 : Nat.Prime 491 := by norm_num

private theorem ecPrime1999 : Nat.Prime 1999 := by norm_num

private theorem ecPrime1963019 : Nat.Prime 1963019 := by
  refine fastPratt 1963019 2 21 [2, 491, 1999] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime491 | exact ecPrime1999

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime224491 : Nat.Prime 224491 := by norm_num

private theorem ecPrime2244911 : Nat.Prime 2244911 := by
  refine fastPratt 2244911 7 22 [2, 5, 224491] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime224491

private theorem ecPrime1123 : Nat.Prime 1123 := by norm_num

private theorem ecPrime7219 : Nat.Prime 7219 := by norm_num

private theorem ecPrime48641623 : Nat.Prime 48641623 := by
  refine fastPratt 48641623 3 26 [2, 3, 1123, 7219] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1123 | exact ecPrime7219

private theorem ecPrime12379 : Nat.Prime 12379 := by norm_num

private theorem ecPrime216632501 : Nat.Prime 216632501 := by
  refine fastPratt 216632501 2 28 [2, 2, 5, 5, 5, 5, 7, 12379] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime12379

private theorem ecPrime210747128863782461 : Nat.Prime 210747128863782461 := by
  refine fastPratt 210747128863782461 2 58 [2, 2, 5, 48641623, 216632501] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime48641623 | exact ecPrime216632501

private theorem ecPrime391005697283572954829187861074787836932844800654132579 : Nat.Prime 391005697283572954829187861074787836932844800654132579 := by
  refine partialOrder 391005697283572954829187861074787836932844800654132579 205518901965695435183865896995471451629642089688987840 72440243335440165483233433143022 106 [2, 3, 13, 1963019, 2244911, 210747128863782461] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1963019 | exact ecPrime2244911 | exact ecPrime210747128863782461

private theorem ecPrime274561894697539506662867550472081475031013850761493658462238506767 : Nat.Prime 274561894697539506662867550472081475031013850761493658462238506767 := by
  refine fastPratt 274561894697539506662867550472081475031013850761493658462238506767 5 218 [2, 7, 331, 617, 245593, 391005697283572954829187861074787836932844800654132579] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime331 | exact ecPrime617 | exact ecPrime245593 | exact ecPrime391005697283572954829187861074787836932844800654132579

private theorem ecPrime7138609262136027173234556312274118350806360119798835120018201175943 : Nat.Prime 7138609262136027173234556312274118350806360119798835120018201175943 := by
  refine fastPratt 7138609262136027173234556312274118350806360119798835120018201175943 5 223 [2, 13, 274561894697539506662867550472081475031013850761493658462238506767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime274561894697539506662867550472081475031013850761493658462238506767

public theorem primeLeaf : Nat.Prime 7138609262136027173234556312274118350806360119798835120018201175943 := ecPrime7138609262136027173234556312274118350806360119798835120018201175943

end TailCertificate.DNew.P0526F2

public theorem TailCertificate.DNew.prime_7138609262136027173234556312274118350806360119798835120018201175943 : Nat.Prime 7138609262136027173234556312274118350806360119798835120018201175943 := TailCertificate.DNew.P0526F2.primeLeaf

#print axioms TailCertificate.DNew.prime_7138609262136027173234556312274118350806360119798835120018201175943

