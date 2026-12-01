module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3666F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime149027 : Nat.Prime 149027 := by norm_num

private theorem ecPrime16989079 : Nat.Prime 16989079 := by
  refine fastPratt 16989079 3 25 [2, 3, 19, 149027] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime149027

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime3539 : Nat.Prime 3539 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime91129 : Nat.Prime 91129 := by norm_num

private theorem ecPrime849686797 : Nat.Prime 849686797 := by
  refine fastPratt 849686797 2 30 [2, 2, 3, 3, 7, 37, 91129] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime37 | exact ecPrime91129

private theorem ecPrime18042249447499 : Nat.Prime 18042249447499 := by
  refine fastPratt 18042249447499 2 45 [2, 3, 3539, 849686797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3539 | exact ecPrime849686797

private theorem ecPrime233719299342902047 : Nat.Prime 233719299342902047 := by
  refine fastPratt 233719299342902047 3 58 [2, 3, 17, 127, 18042249447499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime127 | exact ecPrime18042249447499

private theorem ecPrime8413894776344473693 : Nat.Prime 8413894776344473693 := by
  refine fastPratt 8413894776344473693 2 63 [2, 2, 3, 3, 233719299342902047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime233719299342902047

private theorem ecPrime9440389939058499483547 : Nat.Prime 9440389939058499483547 := by
  refine fastPratt 9440389939058499483547 2 73 [2, 3, 11, 17, 8413894776344473693] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime17 | exact ecPrime8413894776344473693

private theorem ecPrime61587275698740492805416646353793 : Nat.Prime 61587275698740492805416646353793 := by
  refine fastPratt 61587275698740492805416646353793 5 106 [2, 2, 2, 2, 2, 2, 2, 3, 16989079, 9440389939058499483547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime16989079 | exact ecPrime9440389939058499483547

public theorem primeLeaf : Nat.Prime 61587275698740492805416646353793 := ecPrime61587275698740492805416646353793

end TailCertificate.DNew.P3666F0

public theorem TailCertificate.DNew.prime_61587275698740492805416646353793 : Nat.Prime 61587275698740492805416646353793 := TailCertificate.DNew.P3666F0.primeLeaf

#print axioms TailCertificate.DNew.prime_61587275698740492805416646353793


namespace TailCertificate.DNew.P3666F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1231 : Nat.Prime 1231 := by norm_num

private theorem ecPrime1567 : Nat.Prime 1567 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime281 : Nat.Prime 281 := by norm_num

private theorem ecPrime3329 : Nat.Prime 3329 := by norm_num

private theorem ecPrime2256302989 : Nat.Prime 2256302989 := by
  refine fastPratt 2256302989 6 32 [2, 2, 3, 3, 67, 281, 3329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime67 | exact ecPrime281 | exact ecPrime3329

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7949 : Nat.Prime 7949 := by norm_num

private theorem ecPrime37039 : Nat.Prime 37039 := by norm_num

private theorem ecPrime14721150551 : Nat.Prime 14721150551 := by
  refine fastPratt 14721150551 7 34 [2, 5, 5, 7949, 37039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7949 | exact ecPrime37039

private theorem ecPrime1999 : Nat.Prime 1999 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime352483 : Nat.Prime 352483 := by norm_num

private theorem ecPrime86005853 : Nat.Prime 86005853 := by
  refine fastPratt 86005853 2 27 [2, 2, 61, 352483] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime352483

private theorem ecPrime431 : Nat.Prime 431 := by norm_num

private theorem ecPrime677 : Nat.Prime 677 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime24043 : Nat.Prime 24043 := by norm_num

private theorem ecPrime25389409 : Nat.Prime 25389409 := by
  refine fastPratt 25389409 7 25 [2, 2, 2, 2, 2, 3, 11, 24043] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime24043

private theorem ecPrime118532791742129 : Nat.Prime 118532791742129 := by
  refine fastPratt 118532791742129 3 47 [2, 2, 2, 2, 431, 677, 25389409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime431 | exact ecPrime677 | exact ecPrime25389409

private theorem ecPrime26158178874476726654462782336621010415390892155449713 : Nat.Prime 26158178874476726654462782336621010415390892155449713 := by
  refine partialOrder 26158178874476726654462782336621010415390892155449713 19756074964127407389252961725017135839321628865131007 8803655946998237463001760016 93 [2, 2, 2, 2, 3, 3, 3, 1999, 86005853, 118532791742129] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1999 | exact ecPrime86005853 | exact ecPrime118532791742129

private theorem ecPrime3351997786811951573400546395070183118702694877364887129370943308801765072894679 : Nat.Prime 3351997786811951573400546395070183118702694877364887129370943308801765072894679 := by
  refine fastPratt 3351997786811951573400546395070183118702694877364887129370943308801765072894679 7 261 [2, 1231, 1567, 2256302989, 14721150551, 26158178874476726654462782336621010415390892155449713] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1231 | exact ecPrime1567 | exact ecPrime2256302989 | exact ecPrime14721150551 | exact ecPrime26158178874476726654462782336621010415390892155449713

public theorem primeLeaf : Nat.Prime 3351997786811951573400546395070183118702694877364887129370943308801765072894679 := ecPrime3351997786811951573400546395070183118702694877364887129370943308801765072894679

end TailCertificate.DNew.P3666F1

public theorem TailCertificate.DNew.prime_3351997786811951573400546395070183118702694877364887129370943308801765072894679 : Nat.Prime 3351997786811951573400546395070183118702694877364887129370943308801765072894679 := TailCertificate.DNew.P3666F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3351997786811951573400546395070183118702694877364887129370943308801765072894679

