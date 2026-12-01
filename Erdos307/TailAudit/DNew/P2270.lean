module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2270F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime915017 : Nat.Prime 915017 := by norm_num

public theorem primeLeaf : Nat.Prime 915017 := ecPrime915017

end TailCertificate.DNew.P2270F0

public theorem TailCertificate.DNew.prime_915017 : Nat.Prime 915017 := TailCertificate.DNew.P2270F0.primeLeaf

#print axioms TailCertificate.DNew.prime_915017


namespace TailCertificate.DNew.P2270F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime54577 : Nat.Prime 54577 := by norm_num

private theorem ecPrime133097 : Nat.Prime 133097 := by norm_num

private theorem ecPrime14528069939 : Nat.Prime 14528069939 := by
  refine fastPratt 14528069939 2 34 [2, 54577, 133097] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime54577 | exact ecPrime133097

public theorem primeLeaf : Nat.Prime 14528069939 := ecPrime14528069939

end TailCertificate.DNew.P2270F1

public theorem TailCertificate.DNew.prime_14528069939 : Nat.Prime 14528069939 := TailCertificate.DNew.P2270F1.primeLeaf

#print axioms TailCertificate.DNew.prime_14528069939


namespace TailCertificate.DNew.P2270F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime601 : Nat.Prime 601 := by norm_num

private theorem ecPrime863 : Nat.Prime 863 := by norm_num

private theorem ecPrime1037327 : Nat.Prime 1037327 := by
  refine fastPratt 1037327 5 20 [2, 601, 863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime601 | exact ecPrime863

private theorem ecPrime58090313 : Nat.Prime 58090313 := by
  refine fastPratt 58090313 3 26 [2, 2, 2, 7, 1037327] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1037327

private theorem ecPrime1394167513 : Nat.Prime 1394167513 := by
  refine fastPratt 1394167513 10 31 [2, 2, 2, 3, 58090313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime58090313

private theorem ecPrime1393259397705310530561537719 : Nat.Prime 1393259397705310530561537719 := by
  refine blsCheck 1393259397705310530561537719 402182200835486933174816025 621798710798 351246297347 3603 351246297346 40 [2, 223, 1394167513] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime223 | exact ecPrime1394167513

public theorem primeLeaf : Nat.Prime 1393259397705310530561537719 := ecPrime1393259397705310530561537719

end TailCertificate.DNew.P2270F2

public theorem TailCertificate.DNew.prime_1393259397705310530561537719 : Nat.Prime 1393259397705310530561537719 := TailCertificate.DNew.P2270F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1393259397705310530561537719


namespace TailCertificate.DNew.P2270F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime6135251 : Nat.Prime 6135251 := by
  refine fastPratt 6135251 2 23 [2, 5, 5, 5, 11, 23, 97] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime23 | exact ecPrime97

private theorem ecPrime36811507 : Nat.Prime 36811507 := by
  refine fastPratt 36811507 2 26 [2, 3, 6135251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime6135251

private theorem ecPrime13121 : Nat.Prime 13121 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime745567 : Nat.Prime 745567 := by norm_num

private theorem ecPrime11138039445967437689557 : Nat.Prime 11138039445967437689557 := by
  refine partialOrder 11138039445967437689557 8419017763423584309278 110376720948 37 [2, 2, 3, 13, 13, 73, 745567] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime73 | exact ecPrime745567

private theorem ecPrime4455215778386975075822801 : Nat.Prime 4455215778386975075822801 := by
  refine fastPratt 4455215778386975075822801 3 82 [2, 2, 2, 2, 5, 5, 11138039445967437689557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11138039445967437689557

private theorem ecPrime3411153860754119390624283863714292531941683513019436034981 : Nat.Prime 3411153860754119390624283863714292531941683513019436034981 := by
  refine partialOrder 3411153860754119390624283863714292531941683513019436034981 1973437503666273846001930849061020102587860455179934135126 115744634731866689940344524403580 107 [2, 2, 3, 3, 5, 11, 13121, 4455215778386975075822801] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime13121 | exact ecPrime4455215778386975075822801

private theorem ecPrime35724583696508164354025043768535578916021607272804725029891390351411501 : Nat.Prime 35724583696508164354025043768535578916021607272804725029891390351411501 := by
  refine fastPratt 35724583696508164354025043768535578916021607272804725029891390351411501 2 235 [2, 2, 5, 5, 5, 569, 36811507, 3411153860754119390624283863714292531941683513019436034981] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime569 | exact ecPrime36811507 | exact ecPrime3411153860754119390624283863714292531941683513019436034981

public theorem primeLeaf : Nat.Prime 35724583696508164354025043768535578916021607272804725029891390351411501 := ecPrime35724583696508164354025043768535578916021607272804725029891390351411501

end TailCertificate.DNew.P2270F3

public theorem TailCertificate.DNew.prime_35724583696508164354025043768535578916021607272804725029891390351411501 : Nat.Prime 35724583696508164354025043768535578916021607272804725029891390351411501 := TailCertificate.DNew.P2270F3.primeLeaf

#print axioms TailCertificate.DNew.prime_35724583696508164354025043768535578916021607272804725029891390351411501

