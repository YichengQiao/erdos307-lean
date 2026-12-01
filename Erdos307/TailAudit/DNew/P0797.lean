module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0797F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime133201 : Nat.Prime 133201 := by norm_num

public theorem primeLeaf : Nat.Prime 133201 := ecPrime133201

end TailCertificate.DNew.P0797F0

public theorem TailCertificate.DNew.prime_133201 : Nat.Prime 133201 := TailCertificate.DNew.P0797F0.primeLeaf

#print axioms TailCertificate.DNew.prime_133201


namespace TailCertificate.DNew.P0797F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime1997 : Nat.Prime 1997 := by norm_num

private theorem ecPrime29423 : Nat.Prime 29423 := by norm_num

private theorem ecPrime3407948399 : Nat.Prime 3407948399 := by
  refine fastPratt 3407948399 7 32 [2, 29, 1997, 29423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime1997 | exact ecPrime29423

private theorem ecPrime24733038373691268038955029533324153 : Nat.Prime 24733038373691268038955029533324153 := by
  refine blsCheck 24733038373691268038955029533324153 10441132293022404539063651589917370 834020395790472 766889438929759 35556 766889438929758 50 [2, 2, 2, 3, 3, 3, 11, 103, 3407948399] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime103 | exact ecPrime3407948399

public theorem primeLeaf : Nat.Prime 24733038373691268038955029533324153 := ecPrime24733038373691268038955029533324153

end TailCertificate.DNew.P0797F1

public theorem TailCertificate.DNew.prime_24733038373691268038955029533324153 : Nat.Prime 24733038373691268038955029533324153 := TailCertificate.DNew.P0797F1.primeLeaf

#print axioms TailCertificate.DNew.prime_24733038373691268038955029533324153


namespace TailCertificate.DNew.P0797F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime259123 : Nat.Prime 259123 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime193601 : Nat.Prime 193601 := by norm_num

private theorem ecPrime10841657 : Nat.Prime 10841657 := by
  refine fastPratt 10841657 3 24 [2, 2, 2, 7, 193601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime193601

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime3125737 : Nat.Prime 3125737 := by
  refine fastPratt 3125737 5 22 [2, 2, 2, 3, 3, 3, 29, 499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime499

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime2707 : Nat.Prime 2707 := by norm_num

private theorem ecPrime5407 : Nat.Prime 5407 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime4305157 : Nat.Prime 4305157 := by
  refine fastPratt 4305157 2 23 [2, 2, 3, 31, 71, 163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime71 | exact ecPrime163

private theorem ecPrime13634960367450155063267170227054060277863858798551 : Nat.Prime 13634960367450155063267170227054060277863858798551 := by
  refine blsCheck 13634960367450155063267170227054060277863858798551 7661262731686037103467406614814940608710572895522 91369578501159850 21897311730758143 1633242366300384 21897311730758142 57 [2, 5, 5, 29, 2707, 5407, 4305157] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime2707 | exact ecPrime5407 | exact ecPrime4305157

private theorem ecPrime255715800684435272021949209184007663264496066456438442523 : Nat.Prime 255715800684435272021949209184007663264496066456438442523 := by
  refine fastPratt 255715800684435272021949209184007663264496066456438442523 2 188 [2, 3, 3125737, 13634960367450155063267170227054060277863858798551] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3125737 | exact ecPrime13634960367450155063267170227054060277863858798551

private theorem ecPrime4310329201432943106869520053461158512730166996568054743431255321984919 : Nat.Prime 4310329201432943106869520053461158512730166996568054743431255321984919 := by
  refine fastPratt 4310329201432943106869520053461158512730166996568054743431255321984919 7 232 [2, 3, 259123, 10841657, 255715800684435272021949209184007663264496066456438442523] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime259123 | exact ecPrime10841657 | exact ecPrime255715800684435272021949209184007663264496066456438442523

public theorem primeLeaf : Nat.Prime 4310329201432943106869520053461158512730166996568054743431255321984919 := ecPrime4310329201432943106869520053461158512730166996568054743431255321984919

end TailCertificate.DNew.P0797F2

public theorem TailCertificate.DNew.prime_4310329201432943106869520053461158512730166996568054743431255321984919 : Nat.Prime 4310329201432943106869520053461158512730166996568054743431255321984919 := TailCertificate.DNew.P0797F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4310329201432943106869520053461158512730166996568054743431255321984919

