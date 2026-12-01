module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2973F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime599 : Nat.Prime 599 := by norm_num

private theorem ecPrime1413641 : Nat.Prime 1413641 := by
  refine fastPratt 1413641 3 21 [2, 2, 2, 5, 59, 599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime59 | exact ecPrime599

private theorem ecPrime148016363885700968024203 : Nat.Prime 148016363885700968024203 := by
  refine blsCheck 148016363885700968024203 11815875847674493459013 14648148042 12209447543 689 12209447542 34 [2, 3, 11, 157, 1413641] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime157 | exact ecPrime1413641

public theorem primeLeaf : Nat.Prime 148016363885700968024203 := ecPrime148016363885700968024203

end TailCertificate.DNew.P2973F0

public theorem TailCertificate.DNew.prime_148016363885700968024203 : Nat.Prime 148016363885700968024203 := TailCertificate.DNew.P2973F0.primeLeaf

#print axioms TailCertificate.DNew.prime_148016363885700968024203


namespace TailCertificate.DNew.P2973F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime15973 : Nat.Prime 15973 := by norm_num

private theorem ecPrime88043177 : Nat.Prime 88043177 := by
  refine fastPratt 88043177 3 27 [2, 2, 2, 13, 53, 15973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime53 | exact ecPrime15973

private theorem ecPrime528259063 : Nat.Prime 528259063 := by
  refine fastPratt 528259063 5 29 [2, 3, 88043177] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime88043177

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime136111 : Nat.Prime 136111 := by norm_num

private theorem ecPrime17149987 : Nat.Prime 17149987 := by
  refine fastPratt 17149987 2 25 [2, 3, 3, 7, 136111] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime136111

private theorem ecPrime685999481 : Nat.Prime 685999481 := by
  refine fastPratt 685999481 3 30 [2, 2, 2, 5, 17149987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17149987

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime719 : Nat.Prime 719 := by norm_num

private theorem ecPrime55439 : Nat.Prime 55439 := by norm_num

private theorem ecPrime27719501 : Nat.Prime 27719501 := by
  refine fastPratt 27719501 2 25 [2, 2, 5, 5, 5, 55439] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime55439

private theorem ecPrime55446153631259 : Nat.Prime 55446153631259 := by
  refine fastPratt 55446153631259 2 46 [2, 13, 107, 719, 27719501] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime107 | exact ecPrime719 | exact ecPrime27719501

private theorem ecPrime261095331905082304686185747785600985043865966833162240566106664278161164798256122451567 : Nat.Prime 261095331905082304686185747785600985043865966833162240566106664278161164798256122451567 := by
  refine blsCheck 261095331905082304686185747785600985043865966833162240566106664278161164798256122451567 179044345994883914178640540089278252492620293019583048252727245825677940743170585728030 40185757898335791195996853370954 13996620642422618525815655118169 161679434028444077781365 13996620642422618525815655118168 105 [2, 528259063, 685999481, 55446153631259] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime528259063 | exact ecPrime685999481 | exact ecPrime55446153631259

public theorem primeLeaf : Nat.Prime 261095331905082304686185747785600985043865966833162240566106664278161164798256122451567 := ecPrime261095331905082304686185747785600985043865966833162240566106664278161164798256122451567

end TailCertificate.DNew.P2973F1

public theorem TailCertificate.DNew.prime_261095331905082304686185747785600985043865966833162240566106664278161164798256122451567 : Nat.Prime 261095331905082304686185747785600985043865966833162240566106664278161164798256122451567 := TailCertificate.DNew.P2973F1.primeLeaf

#print axioms TailCertificate.DNew.prime_261095331905082304686185747785600985043865966833162240566106664278161164798256122451567

