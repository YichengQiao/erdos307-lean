module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0957F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime2141 : Nat.Prime 2141 := by norm_num

private theorem ecPrime20634959 : Nat.Prime 20634959 := by
  refine fastPratt 20634959 7 25 [2, 61, 79, 2141] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime79 | exact ecPrime2141

private theorem ecPrime2130345162861715015409 : Nat.Prime 2130345162861715015409 := by
  refine blsCheck 2130345162861715015409 964193432800268718604 330159344 171696465 19543 171696464 29 [2, 2, 2, 2, 20634959] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime20634959

private theorem ecPrime4260690325723430030819 : Nat.Prime 4260690325723430030819 := by
  refine fastPratt 4260690325723430030819 2 72 [2, 2130345162861715015409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2130345162861715015409

public theorem primeLeaf : Nat.Prime 4260690325723430030819 := ecPrime4260690325723430030819

end TailCertificate.DNew.P0957F0

public theorem TailCertificate.DNew.prime_4260690325723430030819 : Nat.Prime 4260690325723430030819 := TailCertificate.DNew.P0957F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4260690325723430030819


namespace TailCertificate.DNew.P0957F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1109 : Nat.Prime 1109 := by norm_num

private theorem ecPrime1153 : Nat.Prime 1153 := by norm_num

private theorem ecPrime16729 : Nat.Prime 16729 := by norm_num

private theorem ecPrime47051 : Nat.Prime 47051 := by norm_num

private theorem ecPrime117979 : Nat.Prime 117979 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime449011 : Nat.Prime 449011 := by norm_num

private theorem ecPrime39512969 : Nat.Prime 39512969 := by
  refine fastPratt 39512969 3 26 [2, 2, 2, 11, 449011] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime449011

private theorem ecPrime21099925447 : Nat.Prime 21099925447 := by
  refine fastPratt 21099925447 6 35 [2, 3, 89, 39512969] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime89 | exact ecPrime39512969

private theorem ecPrime13630551838763 : Nat.Prime 13630551838763 := by
  refine fastPratt 13630551838763 2 44 [2, 17, 19, 21099925447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime19 | exact ecPrime21099925447

private theorem ecPrime20553293416499982159977626888551453944654334670706792209487707728649568940015556156765447 : Nat.Prime 20553293416499982159977626888551453944654334670706792209487707728649568940015556156765447 := by
  refine blsCheck 20553293416499982159977626888551453944654334670706792209487707728649568940015556156765447 7732793474403708065424700898319852095842852411667181210222813206962608939136683754342346 9711114900565697960814454081864746 2111869791914795600390206156313479 217943156671091920632 2111869791914795600390206156313478 113 [2, 3, 1109, 1153, 16729, 47051, 117979, 13630551838763] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1109 | exact ecPrime1153 | exact ecPrime16729 | exact ecPrime47051 | exact ecPrime117979 | exact ecPrime13630551838763

public theorem primeLeaf : Nat.Prime 20553293416499982159977626888551453944654334670706792209487707728649568940015556156765447 := ecPrime20553293416499982159977626888551453944654334670706792209487707728649568940015556156765447

end TailCertificate.DNew.P0957F1

public theorem TailCertificate.DNew.prime_20553293416499982159977626888551453944654334670706792209487707728649568940015556156765447 : Nat.Prime 20553293416499982159977626888551453944654334670706792209487707728649568940015556156765447 := TailCertificate.DNew.P0957F1.primeLeaf

#print axioms TailCertificate.DNew.prime_20553293416499982159977626888551453944654334670706792209487707728649568940015556156765447

