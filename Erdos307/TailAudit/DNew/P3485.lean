module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3485F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime13217 : Nat.Prime 13217 := by norm_num

private theorem ecPrime20169143 : Nat.Prime 20169143 := by
  refine fastPratt 20169143 5 25 [2, 7, 109, 13217] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime109 | exact ecPrime13217

private theorem ecPrime524397719 : Nat.Prime 524397719 := by
  refine fastPratt 524397719 17 29 [2, 13, 20169143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime20169143

private theorem ecPrime4087155821887 : Nat.Prime 4087155821887 := by
  refine fastPratt 4087155821887 5 42 [2, 3, 3, 433, 524397719] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime433 | exact ecPrime524397719

private theorem ecPrime61108631122472949064174827348565283 : Nat.Prime 61108631122472949064174827348565283 := by
  refine blsCheck 61108631122472949064174827348565283 8936019916099955952158620379822499 5207036517084038 4325979177080525 2253 4325979177080524 53 [2, 7, 7, 13, 4087155821887] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime4087155821887

private theorem ecPrime1119876773950439264550067885989807376259 : Nat.Prime 1119876773950439264550067885989807376259 := by
  refine fastPratt 1119876773950439264550067885989807376259 2 130 [2, 7, 7, 11, 17, 61108631122472949064174827348565283] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime17 | exact ecPrime61108631122472949064174827348565283

public theorem primeLeaf : Nat.Prime 1119876773950439264550067885989807376259 := ecPrime1119876773950439264550067885989807376259

end TailCertificate.DNew.P3485F0

public theorem TailCertificate.DNew.prime_1119876773950439264550067885989807376259 : Nat.Prime 1119876773950439264550067885989807376259 := TailCertificate.DNew.P3485F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1119876773950439264550067885989807376259


namespace TailCertificate.DNew.P3485F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime9029 : Nat.Prime 9029 := by norm_num

private theorem ecPrime691 : Nat.Prime 691 := by norm_num

private theorem ecPrime4793 : Nat.Prime 4793 := by norm_num

private theorem ecPrime6623927 : Nat.Prime 6623927 := by
  refine fastPratt 6623927 5 23 [2, 691, 4793] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime691 | exact ecPrime4793

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime141767 : Nat.Prime 141767 := by norm_num

private theorem ecPrime807221299 : Nat.Prime 807221299 := by
  refine fastPratt 807221299 11 30 [2, 3, 13, 73, 141767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime73 | exact ecPrime141767

private theorem ecPrime67548719089919082314982140586841536795744444897631302654667147898242409 : Nat.Prime 67548719089919082314982140586841536795744444897631302654667147898242409 := by
  refine blsCheck 67548719089919082314982140586841536795744444897631302654667147898242409 16509421724910129268372829164079473914200866194014160364643857741260976 2484570597735562199618888 1605114815359701480781909 10942446577677144756914 1605114815359701480781908 82 [2, 2, 2, 7, 919, 9029, 6623927, 807221299] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime919 | exact ecPrime9029 | exact ecPrime6623927 | exact ecPrime807221299

public theorem primeLeaf : Nat.Prime 67548719089919082314982140586841536795744444897631302654667147898242409 := ecPrime67548719089919082314982140586841536795744444897631302654667147898242409

end TailCertificate.DNew.P3485F1

public theorem TailCertificate.DNew.prime_67548719089919082314982140586841536795744444897631302654667147898242409 : Nat.Prime 67548719089919082314982140586841536795744444897631302654667147898242409 := TailCertificate.DNew.P3485F1.primeLeaf

#print axioms TailCertificate.DNew.prime_67548719089919082314982140586841536795744444897631302654667147898242409

