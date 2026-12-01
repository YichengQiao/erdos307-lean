module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3450F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23333 : Nat.Prime 23333 := by norm_num

private theorem ecPrime1259983 : Nat.Prime 1259983 := by
  refine fastPratt 1259983 5 21 [2, 3, 3, 3, 23333] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23333

public theorem primeLeaf : Nat.Prime 1259983 := ecPrime1259983

end TailCertificate.DNew.P3450F0

public theorem TailCertificate.DNew.prime_1259983 : Nat.Prime 1259983 := TailCertificate.DNew.P3450F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1259983


namespace TailCertificate.DNew.P3450F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime2111 : Nat.Prime 2111 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime709 : Nat.Prime 709 := by norm_num

private theorem ecPrime70957 : Nat.Prime 70957 := by norm_num

private theorem ecPrime74154748163 : Nat.Prime 74154748163 := by
  refine fastPratt 74154748163 5 37 [2, 11, 67, 709, 70957] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime67 | exact ecPrime709 | exact ecPrime70957

private theorem ecPrime60111618574883713 : Nat.Prime 60111618574883713 := by
  refine fastPratt 60111618574883713 10 56 [2, 2, 2, 2, 2, 2, 2, 3, 2111, 74154748163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2111 | exact ecPrime74154748163

public theorem primeLeaf : Nat.Prime 60111618574883713 := ecPrime60111618574883713

end TailCertificate.DNew.P3450F1

public theorem TailCertificate.DNew.prime_60111618574883713 : Nat.Prime 60111618574883713 := TailCertificate.DNew.P3450F1.primeLeaf

#print axioms TailCertificate.DNew.prime_60111618574883713


namespace TailCertificate.DNew.P3450F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime13099 : Nat.Prime 13099 := by norm_num

private theorem ecPrime381169 : Nat.Prime 381169 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime32143 : Nat.Prime 32143 := by norm_num

private theorem ecPrime9000041 : Nat.Prime 9000041 := by
  refine fastPratt 9000041 3 24 [2, 2, 2, 5, 7, 32143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime32143

private theorem ecPrime234001067 : Nat.Prime 234001067 := by
  refine fastPratt 234001067 2 28 [2, 13, 9000041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime9000041

private theorem ecPrime733 : Nat.Prime 733 := by norm_num

private theorem ecPrime589231 : Nat.Prime 589231 := by norm_num

private theorem ecPrime5182875877 : Nat.Prime 5182875877 := by
  refine fastPratt 5182875877 2 33 [2, 2, 3, 733, 589231] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime733 | exact ecPrime589231

private theorem ecPrime8086381125412733915824702639921316694109219982218385601615733895764999136930482736392090213 : Nat.Prime 8086381125412733915824702639921316694109219982218385601615733895764999136930482736392090213 := by
  refine blsCheck 8086381125412733915824702639921316694109219982218385601615733895764999136930482736392090213 5198643592045433869679953809449611016398851030939260456159461809238893976147644908613667515 782271944148995951764009609789862652 98640370453432849837322051273609119 13214133712254707006 98640370453432849837322051273609118 120 [2, 2, 3, 3, 3, 23, 131, 397, 13099, 381169, 234001067, 5182875877] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime131 | exact ecPrime397 | exact ecPrime13099 | exact ecPrime381169 | exact ecPrime234001067 | exact ecPrime5182875877

public theorem primeLeaf : Nat.Prime 8086381125412733915824702639921316694109219982218385601615733895764999136930482736392090213 := ecPrime8086381125412733915824702639921316694109219982218385601615733895764999136930482736392090213

end TailCertificate.DNew.P3450F2

public theorem TailCertificate.DNew.prime_8086381125412733915824702639921316694109219982218385601615733895764999136930482736392090213 : Nat.Prime 8086381125412733915824702639921316694109219982218385601615733895764999136930482736392090213 := TailCertificate.DNew.P3450F2.primeLeaf

#print axioms TailCertificate.DNew.prime_8086381125412733915824702639921316694109219982218385601615733895764999136930482736392090213

