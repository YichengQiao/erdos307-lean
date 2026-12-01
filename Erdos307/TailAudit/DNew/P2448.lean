module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2448F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime4603 : Nat.Prime 4603 := by norm_num

private theorem ecPrime45090989 : Nat.Prime 45090989 := by
  refine fastPratt 45090989 2 26 [2, 2, 31, 79, 4603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime79 | exact ecPrime4603

private theorem ecPrime8747651867 : Nat.Prime 8747651867 := by
  refine fastPratt 8747651867 2 34 [2, 97, 45090989] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime45090989

private theorem ecPrime1994464625677 : Nat.Prime 1994464625677 := by
  refine fastPratt 1994464625677 5 41 [2, 2, 3, 19, 8747651867] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime8747651867

public theorem primeLeaf : Nat.Prime 1994464625677 := ecPrime1994464625677

end TailCertificate.DNew.P2448F0

public theorem TailCertificate.DNew.prime_1994464625677 : Nat.Prime 1994464625677 := TailCertificate.DNew.P2448F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1994464625677


namespace TailCertificate.DNew.P2448F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime18713 : Nat.Prime 18713 := by norm_num

private theorem ecPrime349 : Nat.Prime 349 := by norm_num

private theorem ecPrime24977 : Nat.Prime 24977 := by norm_num

private theorem ecPrime17433947 : Nat.Prime 17433947 := by
  refine fastPratt 17433947 2 25 [2, 349, 24977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime349 | exact ecPrime24977

private theorem ecPrime3900417809325281074763 : Nat.Prime 3900417809325281074763 := by
  refine partialOrder 3900417809325281074763 742600795055858308872 652482900422 40 [2, 18713, 17433947] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime18713 | exact ecPrime17433947

public theorem primeLeaf : Nat.Prime 3900417809325281074763 := ecPrime3900417809325281074763

end TailCertificate.DNew.P2448F1

public theorem TailCertificate.DNew.prime_3900417809325281074763 : Nat.Prime 3900417809325281074763 := TailCertificate.DNew.P2448F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3900417809325281074763


namespace TailCertificate.DNew.P2448F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime1879 : Nat.Prime 1879 := by norm_num

private theorem ecPrime1973 : Nat.Prime 1973 := by norm_num

private theorem ecPrime605300658937061635719869 : Nat.Prime 605300658937061635719869 := by
  refine blsCheck 605300658937061635719869 144367985930859301111473 430042972 341355249 3273010 341355248 29 [2, 2, 29, 1879, 1973] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime1879 | exact ecPrime1973

public theorem primeLeaf : Nat.Prime 605300658937061635719869 := ecPrime605300658937061635719869

end TailCertificate.DNew.P2448F2

public theorem TailCertificate.DNew.prime_605300658937061635719869 : Nat.Prime 605300658937061635719869 := TailCertificate.DNew.P2448F2.primeLeaf

#print axioms TailCertificate.DNew.prime_605300658937061635719869


namespace TailCertificate.DNew.P2448F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime1193 : Nat.Prime 1193 := by norm_num

private theorem ecPrime13127773 : Nat.Prime 13127773 := by
  refine fastPratt 13127773 2 24 [2, 2, 3, 7, 131, 1193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime131 | exact ecPrime1193

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime128831 : Nat.Prime 128831 := by norm_num

private theorem ecPrime1138866041 : Nat.Prime 1138866041 := by
  refine fastPratt 1138866041 3 31 [2, 2, 2, 5, 13, 17, 128831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime17 | exact ecPrime128831

private theorem ecPrime136885759900631166162911546070966817889979770776916294927 : Nat.Prime 136885759900631166162911546070966817889979770776916294927 := by
  refine blsCheck 136885759900631166162911546070966817889979770776916294927 85164685579863058840475895123544354815186092362154310968 24691772816773847443834 18964799587385551878521 224519324177 18964799587385551878520 75 [2, 7, 23, 23, 223, 13127773, 1138866041] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23 | exact ecPrime223 | exact ecPrime13127773 | exact ecPrime1138866041

public theorem primeLeaf : Nat.Prime 136885759900631166162911546070966817889979770776916294927 := ecPrime136885759900631166162911546070966817889979770776916294927

end TailCertificate.DNew.P2448F3

public theorem TailCertificate.DNew.prime_136885759900631166162911546070966817889979770776916294927 : Nat.Prime 136885759900631166162911546070966817889979770776916294927 := TailCertificate.DNew.P2448F3.primeLeaf

#print axioms TailCertificate.DNew.prime_136885759900631166162911546070966817889979770776916294927

