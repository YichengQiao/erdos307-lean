module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1586F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime1087 : Nat.Prime 1087 := by norm_num

private theorem ecPrime3324047 : Nat.Prime 3324047 := by
  refine fastPratt 3324047 5 22 [2, 11, 139, 1087] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime139 | exact ecPrime1087

private theorem ecPrime66480941 : Nat.Prime 66480941 := by
  refine fastPratt 66480941 2 26 [2, 2, 5, 3324047] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime3324047

private theorem ecPrime3406483416841 : Nat.Prime 3406483416841 := by
  refine fastPratt 3406483416841 13 42 [2, 2, 2, 3, 5, 7, 61, 66480941] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime61 | exact ecPrime66480941

private theorem ecPrime15940870726568034127902780817 : Nat.Prime 15940870726568034127902780817 := by
  refine partialOrder 15940870726568034127902780817 15689752188505028043661788258 1471600836075312 51 [2, 2, 2, 2, 3, 3, 3, 3406483416841] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3406483416841

public theorem primeLeaf : Nat.Prime 15940870726568034127902780817 := ecPrime15940870726568034127902780817

end TailCertificate.DNew.P1586F0

public theorem TailCertificate.DNew.prime_15940870726568034127902780817 : Nat.Prime 15940870726568034127902780817 := TailCertificate.DNew.P1586F0.primeLeaf

#print axioms TailCertificate.DNew.prime_15940870726568034127902780817


namespace TailCertificate.DNew.P1586F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime546101 : Nat.Prime 546101 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime70313 : Nat.Prime 70313 := by norm_num

private theorem ecPrime103781989 : Nat.Prime 103781989 := by
  refine fastPratt 103781989 6 27 [2, 2, 3, 3, 41, 70313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime70313

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime42863 : Nat.Prime 42863 := by norm_num

private theorem ecPrime340591 : Nat.Prime 340591 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime8081 : Nat.Prime 8081 := by norm_num

private theorem ecPrime67411703 : Nat.Prime 67411703 := by
  refine fastPratt 67411703 5 27 [2, 43, 97, 8081] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime97 | exact ecPrime8081

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime1699 : Nat.Prime 1699 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime4259 : Nat.Prime 4259 := by norm_num

private theorem ecPrime9080189 : Nat.Prime 9080189 := by
  refine fastPratt 9080189 2 24 [2, 2, 13, 41, 4259] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime41 | exact ecPrime4259

private theorem ecPrime36038035235297 : Nat.Prime 36038035235297 := by
  refine fastPratt 36038035235297 3 46 [2, 2, 2, 2, 2, 73, 1699, 9080189] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime1699 | exact ecPrime9080189

private theorem ecPrime288304281882377 : Nat.Prime 288304281882377 := by
  refine fastPratt 288304281882377 3 49 [2, 2, 2, 36038035235297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime36038035235297

private theorem ecPrime2055679283766683876698262131725450264966797987 : Nat.Prime 2055679283766683876698262131725450264966797987 := by
  refine blsCheck 2055679283766683876698262131725450264966797987 2048957352509104486839709242862780022920827970 480314933616040082 180509508947996231 8910522681 180509508947996230 59 [2, 7, 7, 17, 288304281882377] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime288304281882377

private theorem ecPrime1177414485551646932795232447776139017178674801234345920871336286367 : Nat.Prime 1177414485551646932795232447776139017178674801234345920871336286367 := by
  refine fastPratt 1177414485551646932795232447776139017178674801234345920871336286367 6 220 [2, 3, 97, 42863, 340591, 67411703, 2055679283766683876698262131725450264966797987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime42863 | exact ecPrime340591 | exact ecPrime67411703 | exact ecPrime2055679283766683876698262131725450264966797987

private theorem ecPrime934226907890682866702315991573994807178842489642513271659838235573082487006535683 : Nat.Prime 934226907890682866702315991573994807178842489642513271659838235573082487006535683 := by
  refine fastPratt 934226907890682866702315991573994807178842489642513271659838235573082487006535683 2 269 [2, 7, 546101, 103781989, 1177414485551646932795232447776139017178674801234345920871336286367] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime546101 | exact ecPrime103781989 | exact ecPrime1177414485551646932795232447776139017178674801234345920871336286367

public theorem primeLeaf : Nat.Prime 934226907890682866702315991573994807178842489642513271659838235573082487006535683 := ecPrime934226907890682866702315991573994807178842489642513271659838235573082487006535683

end TailCertificate.DNew.P1586F1

public theorem TailCertificate.DNew.prime_934226907890682866702315991573994807178842489642513271659838235573082487006535683 : Nat.Prime 934226907890682866702315991573994807178842489642513271659838235573082487006535683 := TailCertificate.DNew.P1586F1.primeLeaf

#print axioms TailCertificate.DNew.prime_934226907890682866702315991573994807178842489642513271659838235573082487006535683

