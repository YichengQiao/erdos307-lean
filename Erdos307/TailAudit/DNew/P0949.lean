module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0949F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime205339 : Nat.Prime 205339 := by norm_num

private theorem ecPrime39144184249 : Nat.Prime 39144184249 := by
  refine fastPratt 39144184249 19 36 [2, 2, 2, 3, 13, 13, 47, 205339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime47 | exact ecPrime205339

private theorem ecPrime1096037158973 : Nat.Prime 1096037158973 := by
  refine fastPratt 1096037158973 2 40 [2, 2, 7, 39144184249] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime39144184249

private theorem ecPrime16677301410933169 : Nat.Prime 16677301410933169 := by
  refine fastPratt 16677301410933169 7 54 [2, 2, 2, 2, 3, 317, 1096037158973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime317 | exact ecPrime1096037158973

public theorem primeLeaf : Nat.Prime 16677301410933169 := ecPrime16677301410933169

end TailCertificate.DNew.P0949F0

public theorem TailCertificate.DNew.prime_16677301410933169 : Nat.Prime 16677301410933169 := TailCertificate.DNew.P0949F0.primeLeaf

#print axioms TailCertificate.DNew.prime_16677301410933169


namespace TailCertificate.DNew.P0949F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime349 : Nat.Prime 349 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime2473 : Nat.Prime 2473 := by norm_num

private theorem ecPrime1234669981 : Nat.Prime 1234669981 := by
  refine fastPratt 1234669981 6 31 [2, 2, 3, 5, 53, 157, 2473] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime53 | exact ecPrime157 | exact ecPrime2473

private theorem ecPrime9369665405212109002942921 : Nat.Prime 9369665405212109002942921 := by
  refine partialOrder 9369665405212109002942921 1192704559469988202549574 3671266495103880 52 [2, 2, 2, 3, 5, 71, 349, 1234669981] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime71 | exact ecPrime349 | exact ecPrime1234669981

private theorem ecPrime112435984862545308035315053 : Nat.Prime 112435984862545308035315053 := by
  refine fastPratt 112435984862545308035315053 5 87 [2, 2, 3, 9369665405212109002942921] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime9369665405212109002942921

public theorem primeLeaf : Nat.Prime 112435984862545308035315053 := ecPrime112435984862545308035315053

end TailCertificate.DNew.P0949F1

public theorem TailCertificate.DNew.prime_112435984862545308035315053 : Nat.Prime 112435984862545308035315053 := TailCertificate.DNew.P0949F1.primeLeaf

#print axioms TailCertificate.DNew.prime_112435984862545308035315053


namespace TailCertificate.DNew.P0949F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime158227 : Nat.Prime 158227 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime1187 : Nat.Prime 1187 := by norm_num

private theorem ecPrime21731597 : Nat.Prime 21731597 := by
  refine fastPratt 21731597 2 25 [2, 2, 23, 199, 1187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime199 | exact ecPrime1187

private theorem ecPrime219233101715603740714032452101 : Nat.Prime 219233101715603740714032452101 := by
  refine partialOrder 219233101715603740714032452101 88295804291431003047545582576 19599594771558300 55 [2, 2, 3, 5, 5, 19, 158227, 21731597] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime158227 | exact ecPrime21731597

public theorem primeLeaf : Nat.Prime 219233101715603740714032452101 := ecPrime219233101715603740714032452101

end TailCertificate.DNew.P0949F2

public theorem TailCertificate.DNew.prime_219233101715603740714032452101 : Nat.Prime 219233101715603740714032452101 := TailCertificate.DNew.P0949F2.primeLeaf

#print axioms TailCertificate.DNew.prime_219233101715603740714032452101


namespace TailCertificate.DNew.P0949F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime94747 : Nat.Prime 94747 := by norm_num

private theorem ecPrime163061 : Nat.Prime 163061 := by norm_num

private theorem ecPrime92697243403 : Nat.Prime 92697243403 := by
  refine fastPratt 92697243403 2 37 [2, 3, 94747, 163061] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime94747 | exact ecPrime163061

private theorem ecPrime1746508125140621867456663738901096716351729 : Nat.Prime 1746508125140621867456663738901096716351729 := by
  refine blsCheck 1746508125140621867456663738901096716351729 1320031921468051801635431662735592850703095 366339505928656 291805054308827 13013769183956 291805054308826 49 [2, 2, 2, 2, 13, 19, 92697243403] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime19 | exact ecPrime92697243403

public theorem primeLeaf : Nat.Prime 1746508125140621867456663738901096716351729 := ecPrime1746508125140621867456663738901096716351729

end TailCertificate.DNew.P0949F3

public theorem TailCertificate.DNew.prime_1746508125140621867456663738901096716351729 : Nat.Prime 1746508125140621867456663738901096716351729 := TailCertificate.DNew.P0949F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1746508125140621867456663738901096716351729

