module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0603
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime5261 : Nat.Prime 5261 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime42023 : Nat.Prime 42023 := by norm_num

private theorem ecPrime11178119 : Nat.Prime 11178119 := by
  refine fastPratt 11178119 7 24 [2, 7, 19, 42023] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime42023

private theorem ecPrime1213 : Nat.Prime 1213 := by norm_num

private theorem ecPrime4937 : Nat.Prime 4937 := by norm_num

private theorem ecPrime35931487 : Nat.Prime 35931487 := by
  refine fastPratt 35931487 6 26 [2, 3, 1213, 4937] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1213 | exact ecPrime4937

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime787 : Nat.Prime 787 := by norm_num

private theorem ecPrime1481 : Nat.Prime 1481 := by norm_num

private theorem ecPrime105269 : Nat.Prime 105269 := by norm_num

private theorem ecPrime770359 : Nat.Prime 770359 := by norm_num

private theorem ecPrime69257 : Nat.Prime 69257 := by norm_num

private theorem ecPrime2077711 : Nat.Prime 2077711 := by
  refine fastPratt 2077711 3 21 [2, 3, 5, 69257] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime69257

private theorem ecPrime1427 : Nat.Prime 1427 := by norm_num

private theorem ecPrime6481 : Nat.Prime 6481 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime8890829 : Nat.Prime 8890829 := by
  refine fastPratt 8890829 2 24 [2, 2, 59, 101, 373] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime101 | exact ecPrime373

private theorem ecPrime7564664241741144934031 : Nat.Prime 7564664241741144934031 := by
  refine partialOrder 7564664241741144934031 3459692659807151190418 576214627490 40 [2, 5, 6481, 8890829] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime6481 | exact ecPrime8890829

private theorem ecPrime6347328213303192926666995357 : Nat.Prime 6347328213303192926666995357 := by
  refine fastPratt 6347328213303192926666995357 14 93 [2, 2, 3, 7, 7, 1427, 7564664241741144934031] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1427 | exact ecPrime7564664241741144934031

private theorem ecPrime365739406957106339933913533340750151916149 : Nat.Prime 365739406957106339933913533340750151916149 := by
  refine fastPratt 365739406957106339933913533340750151916149 2 139 [2, 2, 3, 3, 770359, 2077711, 6347328213303192926666995357] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime770359 | exact ecPrime2077711 | exact ecPrime6347328213303192926666995357

private theorem ecPrime11688526199938137954465592924855470538605143566535693204291 : Nat.Prime 11688526199938137954465592924855470538605143566535693204291 := by
  refine fastPratt 11688526199938137954465592924855470538605143566535693204291 2 193 [2, 5, 7, 61, 61, 787, 1481, 105269, 365739406957106339933913533340750151916149] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime61 | exact ecPrime787 | exact ecPrime1481 | exact ecPrime105269 | exact ecPrime365739406957106339933913533340750151916149

private theorem ecPrime1481914768327379804573495678190417093133357220939334898788123890634725427618181 : Nat.Prime 1481914768327379804573495678190417093133357220939334898788123890634725427618181 := by
  refine fastPratt 1481914768327379804573495678190417093133357220939334898788123890634725427618181 34 260 [2, 2, 3, 5, 5261, 11178119, 35931487, 11688526199938137954465592924855470538605143566535693204291] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime5261 | exact ecPrime11178119 | exact ecPrime35931487 | exact ecPrime11688526199938137954465592924855470538605143566535693204291

public theorem hybridPrime1481914768327379804573495678190417093133357220939334898788123890634725427618181 : Nat.Prime 1481914768327379804573495678190417093133357220939334898788123890634725427618181 := ecPrime1481914768327379804573495678190417093133357220939334898788123890634725427618181

end TailCertificate.ECAll.T0603
