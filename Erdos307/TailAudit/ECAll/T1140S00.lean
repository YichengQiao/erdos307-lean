module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T1140
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime331141 : Nat.Prime 331141 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime41579 : Nat.Prime 41579 := by norm_num

private theorem ecPrime6569483 : Nat.Prime 6569483 := by
  refine fastPratt 6569483 2 23 [2, 79, 41579] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime79 | exact ecPrime41579

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime11083 : Nat.Prime 11083 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime2029 : Nat.Prime 2029 := by norm_num

private theorem ecPrime4159451 : Nat.Prime 4159451 := by
  refine fastPratt 4159451 6 22 [2, 5, 5, 41, 2029] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime41 | exact ecPrime2029

private theorem ecPrime673831063 : Nat.Prime 673831063 := by
  refine fastPratt 673831063 3 30 [2, 3, 3, 3, 3, 4159451] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4159451

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime5471 : Nat.Prime 5471 := by norm_num

private theorem ecPrime21563 : Nat.Prime 21563 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime2963 : Nat.Prime 2963 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime128521 : Nat.Prime 128521 := by norm_num

private theorem ecPrime288144083 : Nat.Prime 288144083 := by
  refine fastPratt 288144083 2 29 [2, 19, 59, 128521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime59 | exact ecPrime128521

private theorem ecPrime292810696952351529505442251446887317 : Nat.Prime 292810696952351529505442251446887317 := by
  refine blsCheck 292810696952351529505442251446887317 254093932109287787475495644832367224 1403599389075276 1386064923948739 148627 1386064923948738 51 [2, 2, 3, 137, 2963, 288144083] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime137 | exact ecPrime2963 | exact ecPrime288144083

private theorem ecPrime12627754116767112061451702535898462432943 : Nat.Prime 12627754116767112061451702535898462432943 := by
  refine fastPratt 12627754116767112061451702535898462432943 5 134 [2, 21563, 292810696952351529505442251446887317] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime21563 | exact ecPrime292810696952351529505442251446887317

private theorem ecPrime864685917744776202023939543406938507440419510949 : Nat.Prime 864685917744776202023939543406938507440419510949 := by
  refine fastPratt 864685917744776202023939543406938507440419510949 17 160 [2, 2, 3, 7, 149, 5471, 12627754116767112061451702535898462432943] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime149 | exact ecPrime5471 | exact ecPrime12627754116767112061451702535898462432943

private theorem ecPrime618438096059250214327304470892395814490749257361407688854455962171 : Nat.Prime 618438096059250214327304470892395814490749257361407688854455962171 := by
  refine fastPratt 618438096059250214327304470892395814490749257361407688854455962171 6 219 [2, 5, 61, 157, 11083, 673831063, 864685917744776202023939543406938507440419510949] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime61 | exact ecPrime157 | exact ecPrime11083 | exact ecPrime673831063 | exact ecPrime864685917744776202023939543406938507440419510949

private theorem ecPrime1248566730984999115656376698471161499536353295330031004789951584535799321695521544651 : Nat.Prime 1248566730984999115656376698471161499536353295330031004789951584535799321695521544651 := by
  refine fastPratt 1248566730984999115656376698471161499536353295330031004789951584535799321695521544651 3 280 [2, 3, 5, 5, 23, 269, 331141, 6569483, 618438096059250214327304470892395814490749257361407688854455962171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime269 | exact ecPrime331141 | exact ecPrime6569483 | exact ecPrime618438096059250214327304470892395814490749257361407688854455962171

public theorem hybridPrime1248566730984999115656376698471161499536353295330031004789951584535799321695521544651 : Nat.Prime 1248566730984999115656376698471161499536353295330031004789951584535799321695521544651 := ecPrime1248566730984999115656376698471161499536353295330031004789951584535799321695521544651

end TailCertificate.ECAll.T1140
