module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0397F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2267 : Nat.Prime 2267 := by norm_num

private theorem ecPrime198362501 : Nat.Prime 198362501 := by
  refine fastPratt 198362501 12 28 [2, 2, 5, 5, 5, 5, 5, 7, 2267] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime2267

private theorem ecPrime396725003 : Nat.Prime 396725003 := by
  refine fastPratt 396725003 2 29 [2, 198362501] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime198362501

public theorem primeLeaf : Nat.Prime 396725003 := ecPrime396725003

end TailCertificate.DNew.P0397F0

public theorem TailCertificate.DNew.prime_396725003 : Nat.Prime 396725003 := TailCertificate.DNew.P0397F0.primeLeaf

#print axioms TailCertificate.DNew.prime_396725003


namespace TailCertificate.DNew.P0397F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime821 : Nat.Prime 821 := by norm_num

private theorem ecPrime14591 : Nat.Prime 14591 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5443 : Nat.Prime 5443 := by norm_num

private theorem ecPrime4136681 : Nat.Prime 4136681 := by
  refine fastPratt 4136681 3 22 [2, 2, 2, 5, 19, 5443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime5443

private theorem ecPrime33093449 : Nat.Prime 33093449 := by
  refine fastPratt 33093449 3 25 [2, 2, 2, 4136681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4136681

private theorem ecPrime811895620175337473 : Nat.Prime 811895620175337473 := by
  refine fastPratt 811895620175337473 3 60 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 821, 14591, 33093449] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime821 | exact ecPrime14591 | exact ecPrime33093449

public theorem primeLeaf : Nat.Prime 811895620175337473 := ecPrime811895620175337473

end TailCertificate.DNew.P0397F1

public theorem TailCertificate.DNew.prime_811895620175337473 : Nat.Prime 811895620175337473 := TailCertificate.DNew.P0397F1.primeLeaf

#print axioms TailCertificate.DNew.prime_811895620175337473


namespace TailCertificate.DNew.P0397F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime3559 : Nat.Prime 3559 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime1259 : Nat.Prime 1259 := by norm_num

private theorem ecPrime472631119 : Nat.Prime 472631119 := by
  refine fastPratt 472631119 3 29 [2, 3, 19, 37, 89, 1259] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime37 | exact ecPrime89 | exact ecPrime1259

private theorem ecPrime3158972818434439 : Nat.Prime 3158972818434439 := by
  refine fastPratt 3158972818434439 3 52 [2, 3, 313, 3559, 472631119] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime313 | exact ecPrime3559 | exact ecPrime472631119

private theorem ecPrime56861510731819903 : Nat.Prime 56861510731819903 := by
  refine fastPratt 56861510731819903 5 56 [2, 3, 3, 3158972818434439] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3158972818434439

private theorem ecPrime5257756451328459150799 : Nat.Prime 5257756451328459150799 := by
  refine fastPratt 5257756451328459150799 3 73 [2, 3, 3, 11, 467, 56861510731819903] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime467 | exact ecPrime56861510731819903

public theorem primeLeaf : Nat.Prime 5257756451328459150799 := ecPrime5257756451328459150799

end TailCertificate.DNew.P0397F2

public theorem TailCertificate.DNew.prime_5257756451328459150799 : Nat.Prime 5257756451328459150799 := TailCertificate.DNew.P0397F2.primeLeaf

#print axioms TailCertificate.DNew.prime_5257756451328459150799


namespace TailCertificate.DNew.P0397F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime2939749 : Nat.Prime 2939749 := by
  refine fastPratt 2939749 2 22 [2, 2, 3, 7, 79, 443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime79 | exact ecPrime443

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime1579 : Nat.Prime 1579 := by norm_num

private theorem ecPrime285533 : Nat.Prime 285533 := by norm_num

private theorem ecPrime85475060510362429129215793 : Nat.Prime 85475060510362429129215793 := by
  refine blsCheck 85475060510362429129215793 76593325088442820170733759 367898991312 188693431919 631 188693431918 39 [2, 2, 2, 2, 3, 17, 1579, 285533] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime1579 | exact ecPrime285533

private theorem ecPrime398086749187829556851047937413712148093635753668333180096003379387 : Nat.Prime 398086749187829556851047937413712148093635753668333180096003379387 := by
  refine partialOrder 398086749187829556851047937413712148093635753668333180096003379387 391026411692923091619461447244217718400571523279784028690174406103 16783677289164571372124203185508391858 124 [2, 7, 13, 367, 2939749, 85475060510362429129215793] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime367 | exact ecPrime2939749 | exact ecPrime85475060510362429129215793

public theorem primeLeaf : Nat.Prime 398086749187829556851047937413712148093635753668333180096003379387 := ecPrime398086749187829556851047937413712148093635753668333180096003379387

end TailCertificate.DNew.P0397F3

public theorem TailCertificate.DNew.prime_398086749187829556851047937413712148093635753668333180096003379387 : Nat.Prime 398086749187829556851047937413712148093635753668333180096003379387 := TailCertificate.DNew.P0397F3.primeLeaf

#print axioms TailCertificate.DNew.prime_398086749187829556851047937413712148093635753668333180096003379387

