module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2039F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime112807 : Nat.Prime 112807 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime690187 : Nat.Prime 690187 := by norm_num

private theorem ecPrime271966806977 : Nat.Prime 271966806977 := by
  refine fastPratt 271966806977 3 38 [2, 2, 2, 2, 2, 2, 47, 131, 690187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime131 | exact ecPrime690187

private theorem ecPrime6527203367449 : Nat.Prime 6527203367449 := by
  refine fastPratt 6527203367449 13 43 [2, 2, 2, 3, 271966806977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime271966806977

private theorem ecPrime2945256921087277373 : Nat.Prime 2945256921087277373 := by
  refine fastPratt 2945256921087277373 2 62 [2, 2, 112807, 6527203367449] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime112807 | exact ecPrime6527203367449

public theorem primeLeaf : Nat.Prime 2945256921087277373 := ecPrime2945256921087277373

end TailCertificate.DNew.P2039F0

public theorem TailCertificate.DNew.prime_2945256921087277373 : Nat.Prime 2945256921087277373 := TailCertificate.DNew.P2039F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2945256921087277373


namespace TailCertificate.DNew.P2039F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime10903 : Nat.Prime 10903 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime321661 : Nat.Prime 321661 := by norm_num

private theorem ecPrime3216611 : Nat.Prime 3216611 := by
  refine fastPratt 3216611 2 22 [2, 5, 321661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime321661

private theorem ecPrime2945939617573 : Nat.Prime 2945939617573 := by
  refine fastPratt 2945939617573 5 42 [2, 2, 3, 7, 10903, 3216611] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime10903 | exact ecPrime3216611

private theorem ecPrime44868529255198438412307193760689 : Nat.Prime 44868529255198438412307193760689 := by
  refine partialOrder 44868529255198438412307193760689 31749174137637807855461152252472 672664068518148528 60 [2, 2, 2, 2, 3, 67, 71, 2945939617573] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime67 | exact ecPrime71 | exact ecPrime2945939617573

public theorem primeLeaf : Nat.Prime 44868529255198438412307193760689 := ecPrime44868529255198438412307193760689

end TailCertificate.DNew.P2039F1

public theorem TailCertificate.DNew.prime_44868529255198438412307193760689 : Nat.Prime 44868529255198438412307193760689 := TailCertificate.DNew.P2039F1.primeLeaf

#print axioms TailCertificate.DNew.prime_44868529255198438412307193760689


namespace TailCertificate.DNew.P2039F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1301 : Nat.Prime 1301 := by norm_num

private theorem ecPrime9397 : Nat.Prime 9397 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime401 : Nat.Prime 401 := by norm_num

private theorem ecPrime24967 : Nat.Prime 24967 := by norm_num

private theorem ecPrime253439 : Nat.Prime 253439 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime823 : Nat.Prime 823 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime2011 : Nat.Prime 2011 := by norm_num

private theorem ecPrime3193469 : Nat.Prime 3193469 := by
  refine fastPratt 3193469 2 22 [2, 2, 397, 2011] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime397 | exact ecPrime2011

private theorem ecPrime1592704342123 : Nat.Prime 1592704342123 := by
  refine fastPratt 1592704342123 3 41 [2, 3, 101, 823, 3193469] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime101 | exact ecPrime823 | exact ecPrime3193469

private theorem ecPrime19643001080318721697846490472390933443021458636590941 : Nat.Prime 19643001080318721697846490472390933443021458636590941 := by
  refine blsCheck 19643001080318721697846490472390933443021458636590941 10458769535076689859788859035932435659947091332972143 80825674942821137010033980 552199415130674802508613 3 552199415130674802508612 87 [2, 2, 5, 401, 24967, 253439, 1592704342123] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime401 | exact ecPrime24967 | exact ecPrime253439 | exact ecPrime1592704342123

private theorem ecPrime960581803113733164643428702922975758539434053989066557690709 : Nat.Prime 960581803113733164643428702922975758539434053989066557690709 := by
  refine fastPratt 960581803113733164643428702922975758539434053989066557690709 2 200 [2, 2, 1301, 9397, 19643001080318721697846490472390933443021458636590941] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1301 | exact ecPrime9397 | exact ecPrime19643001080318721697846490472390933443021458636590941

public theorem primeLeaf : Nat.Prime 960581803113733164643428702922975758539434053989066557690709 := ecPrime960581803113733164643428702922975758539434053989066557690709

end TailCertificate.DNew.P2039F2

public theorem TailCertificate.DNew.prime_960581803113733164643428702922975758539434053989066557690709 : Nat.Prime 960581803113733164643428702922975758539434053989066557690709 := TailCertificate.DNew.P2039F2.primeLeaf

#print axioms TailCertificate.DNew.prime_960581803113733164643428702922975758539434053989066557690709

