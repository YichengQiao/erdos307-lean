module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1912F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime977 : Nat.Prime 977 := by norm_num

private theorem ecPrime6763 : Nat.Prime 6763 := by norm_num

private theorem ecPrime6841 : Nat.Prime 6841 := by norm_num

private theorem ecPrime90403144583 : Nat.Prime 90403144583 := by
  refine fastPratt 90403144583 5 37 [2, 977, 6763, 6841] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime977 | exact ecPrime6763 | exact ecPrime6841

public theorem primeLeaf : Nat.Prime 90403144583 := ecPrime90403144583

end TailCertificate.DNew.P1912F0

public theorem TailCertificate.DNew.prime_90403144583 : Nat.Prime 90403144583 := TailCertificate.DNew.P1912F0.primeLeaf

#print axioms TailCertificate.DNew.prime_90403144583


namespace TailCertificate.DNew.P1912F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime2280547 : Nat.Prime 2280547 := by
  refine fastPratt 2280547 2 22 [2, 3, 3, 31, 61, 67] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime61 | exact ecPrime67

private theorem ecPrime1291 : Nat.Prime 1291 := by norm_num

private theorem ecPrime2281 : Nat.Prime 2281 := by norm_num

private theorem ecPrime3371 : Nat.Prime 3371 := by norm_num

private theorem ecPrime19853646083 : Nat.Prime 19853646083 := by
  refine fastPratt 19853646083 2 35 [2, 1291, 2281, 3371] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1291 | exact ecPrime2281 | exact ecPrime3371

private theorem ecPrime12768162789848567083 : Nat.Prime 12768162789848567083 := by
  refine fastPratt 12768162789848567083 2 64 [2, 3, 47, 2280547, 19853646083] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime2280547 | exact ecPrime19853646083

private theorem ecPrime3180345060346640483301973 : Nat.Prime 3180345060346640483301973 := by
  refine fastPratt 3180345060346640483301973 2 82 [2, 2, 3, 3, 11, 17, 37, 12768162789848567083] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime17 | exact ecPrime37 | exact ecPrime12768162789848567083

public theorem primeLeaf : Nat.Prime 3180345060346640483301973 := ecPrime3180345060346640483301973

end TailCertificate.DNew.P1912F1

public theorem TailCertificate.DNew.prime_3180345060346640483301973 : Nat.Prime 3180345060346640483301973 := TailCertificate.DNew.P1912F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3180345060346640483301973


namespace TailCertificate.DNew.P1912F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime2224279 : Nat.Prime 2224279 := by
  refine fastPratt 2224279 3 22 [2, 3, 3, 7, 127, 139] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime127 | exact ecPrime139

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime39541 : Nat.Prime 39541 := by norm_num

private theorem ecPrime695581 : Nat.Prime 695581 := by norm_num

private theorem ecPrime36635285803573 : Nat.Prime 36635285803573 := by
  refine fastPratt 36635285803573 2 46 [2, 2, 3, 3, 37, 39541, 695581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime39541 | exact ecPrime695581

private theorem ecPrime2076160433409179750475865688338840542915208855185416037410867707717291885561453 : Nat.Prime 2076160433409179750475865688338840542915208855185416037410867707717291885561453 := by
  refine blsCheck 2076160433409179750475865688338840542915208855185416037410867707717291885561453 128028488241456821426666231252294204768605989320769483722398933444618694818806 3060499881127189657817281764 175773061055715021794011835 221654307861693686248222 175773061055715021794011834 92 [2, 2, 3, 11, 13, 43, 509, 2224279, 36635285803573] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime13 | exact ecPrime43 | exact ecPrime509 | exact ecPrime2224279 | exact ecPrime36635285803573

public theorem primeLeaf : Nat.Prime 2076160433409179750475865688338840542915208855185416037410867707717291885561453 := ecPrime2076160433409179750475865688338840542915208855185416037410867707717291885561453

end TailCertificate.DNew.P1912F2

public theorem TailCertificate.DNew.prime_2076160433409179750475865688338840542915208855185416037410867707717291885561453 : Nat.Prime 2076160433409179750475865688338840542915208855185416037410867707717291885561453 := TailCertificate.DNew.P1912F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2076160433409179750475865688338840542915208855185416037410867707717291885561453

