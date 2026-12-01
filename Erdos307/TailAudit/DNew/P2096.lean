module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2096F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime699709 : Nat.Prime 699709 := by norm_num

private theorem ecPrime2798837 : Nat.Prime 2798837 := by
  refine fastPratt 2798837 2 22 [2, 2, 699709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime699709

public theorem primeLeaf : Nat.Prime 2798837 := ecPrime2798837

end TailCertificate.DNew.P2096F0

public theorem TailCertificate.DNew.prime_2798837 : Nat.Prime 2798837 := TailCertificate.DNew.P2096F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2798837


namespace TailCertificate.DNew.P2096F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime857201 : Nat.Prime 857201 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime220903 : Nat.Prime 220903 := by norm_num

private theorem ecPrime15463211 : Nat.Prime 15463211 := by
  refine fastPratt 15463211 6 24 [2, 5, 7, 220903] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime220903

private theorem ecPrime24769685537304370159345474085533 : Nat.Prime 24769685537304370159345474085533 := by
  refine blsCheck 24769685537304370159345474085533 93464511860342670960162086661 477182877566796 372410017673549 108 372410017673548 49 [2, 2, 3, 3, 857201, 15463211] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime857201 | exact ecPrime15463211

public theorem primeLeaf : Nat.Prime 24769685537304370159345474085533 := ecPrime24769685537304370159345474085533

end TailCertificate.DNew.P2096F1

public theorem TailCertificate.DNew.prime_24769685537304370159345474085533 : Nat.Prime 24769685537304370159345474085533 := TailCertificate.DNew.P2096F1.primeLeaf

#print axioms TailCertificate.DNew.prime_24769685537304370159345474085533


namespace TailCertificate.DNew.P2096F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2269 : Nat.Prime 2269 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime1548842041 : Nat.Prime 1548842041 := by
  refine fastPratt 1548842041 7 31 [2, 2, 2, 3, 3, 3, 5, 59, 109, 223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime59 | exact ecPrime109 | exact ecPrime223

private theorem ecPrime719 : Nat.Prime 719 := by norm_num

private theorem ecPrime221987 : Nat.Prime 221987 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime10253 : Nat.Prime 10253 := by norm_num

private theorem ecPrime62921 : Nat.Prime 62921 := by norm_num

private theorem ecPrime1078655709737 : Nat.Prime 1078655709737 := by
  refine fastPratt 1078655709737 3 40 [2, 2, 2, 11, 19, 10253, 62921] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime10253 | exact ecPrime62921

private theorem ecPrime82323003767127841 : Nat.Prime 82323003767127841 := by
  refine fastPratt 82323003767127841 41 57 [2, 2, 2, 2, 2, 3, 3, 5, 53, 1078655709737] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime53 | exact ecPrime1078655709737

private theorem ecPrime2456238775934136800022362803116884816949501606690159429179 : Nat.Prime 2456238775934136800022362803116884816949501606690159429179 := by
  refine blsCheck 2456238775934136800022362803116884816949501606690159429179 10861606088726547469211037526441765827580586174625954352 26278927484370400761616346 3515507197402359714419557 3556766 3515507197402359714419556 85 [2, 719, 221987, 82323003767127841] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime719 | exact ecPrime221987 | exact ecPrime82323003767127841

private theorem ecPrime2175267885645142262244092475590885315854312561292937010619258604371268133 : Nat.Prime 2175267885645142262244092475590885315854312561292937010619258604371268133 := by
  refine fastPratt 2175267885645142262244092475590885315854312561292937010619258604371268133 2 241 [2, 2, 3, 3, 7, 2269, 1548842041, 2456238775934136800022362803116884816949501606690159429179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime2269 | exact ecPrime1548842041 | exact ecPrime2456238775934136800022362803116884816949501606690159429179

public theorem primeLeaf : Nat.Prime 2175267885645142262244092475590885315854312561292937010619258604371268133 := ecPrime2175267885645142262244092475590885315854312561292937010619258604371268133

end TailCertificate.DNew.P2096F2

public theorem TailCertificate.DNew.prime_2175267885645142262244092475590885315854312561292937010619258604371268133 : Nat.Prime 2175267885645142262244092475590885315854312561292937010619258604371268133 := TailCertificate.DNew.P2096F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2175267885645142262244092475590885315854312561292937010619258604371268133

