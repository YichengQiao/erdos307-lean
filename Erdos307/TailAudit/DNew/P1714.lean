module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1714F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime61379 : Nat.Prime 61379 := by norm_num

public theorem primeLeaf : Nat.Prime 61379 := ecPrime61379

end TailCertificate.DNew.P1714F0

public theorem TailCertificate.DNew.prime_61379 : Nat.Prime 61379 := TailCertificate.DNew.P1714F0.primeLeaf

#print axioms TailCertificate.DNew.prime_61379


namespace TailCertificate.DNew.P1714F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime118747 : Nat.Prime 118747 := by norm_num

public theorem primeLeaf : Nat.Prime 118747 := ecPrime118747

end TailCertificate.DNew.P1714F1

public theorem TailCertificate.DNew.prime_118747 : Nat.Prime 118747 := TailCertificate.DNew.P1714F1.primeLeaf

#print axioms TailCertificate.DNew.prime_118747


namespace TailCertificate.DNew.P1714F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime1867 : Nat.Prime 1867 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime15061 : Nat.Prime 15061 := by norm_num

private theorem ecPrime68226331 : Nat.Prime 68226331 := by
  refine fastPratt 68226331 14 27 [2, 3, 5, 151, 15061] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime151 | exact ecPrime15061

private theorem ecPrime325303146209 : Nat.Prime 325303146209 := by
  refine fastPratt 325303146209 3 39 [2, 2, 2, 2, 2, 149, 68226331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime149 | exact ecPrime68226331

private theorem ecPrime1214681947944407 : Nat.Prime 1214681947944407 := by
  refine fastPratt 1214681947944407 5 51 [2, 1867, 325303146209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1867 | exact ecPrime325303146209

private theorem ecPrime15769192967962066890307 : Nat.Prime 15769192967962066890307 := by
  refine fastPratt 15769192967962066890307 3 74 [2, 3, 3, 7, 7, 41, 359, 1214681947944407] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime41 | exact ecPrime359 | exact ecPrime1214681947944407

public theorem primeLeaf : Nat.Prime 15769192967962066890307 := ecPrime15769192967962066890307

end TailCertificate.DNew.P1714F2

public theorem TailCertificate.DNew.prime_15769192967962066890307 : Nat.Prime 15769192967962066890307 := TailCertificate.DNew.P1714F2.primeLeaf

#print axioms TailCertificate.DNew.prime_15769192967962066890307


namespace TailCertificate.DNew.P1714F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime301877 : Nat.Prime 301877 := by norm_num

private theorem ecPrime56882410107830544051200819182709 : Nat.Prime 56882410107830544051200819182709 := by
  refine blsCheck 56882410107830544051200819182709 34514745093009863128147389102907 11217108133252 10297129395069 452080 10297129395068 44 [2, 2, 7, 7, 7, 7, 53, 73, 301877] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime53 | exact ecPrime73 | exact ecPrime301877

public theorem primeLeaf : Nat.Prime 56882410107830544051200819182709 := ecPrime56882410107830544051200819182709

end TailCertificate.DNew.P1714F3

public theorem TailCertificate.DNew.prime_56882410107830544051200819182709 : Nat.Prime 56882410107830544051200819182709 := TailCertificate.DNew.P1714F3.primeLeaf

#print axioms TailCertificate.DNew.prime_56882410107830544051200819182709


namespace TailCertificate.DNew.P1714F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1447 : Nat.Prime 1447 := by norm_num

private theorem ecPrime5503 : Nat.Prime 5503 := by norm_num

private theorem ecPrime1408769 : Nat.Prime 1408769 := by
  refine fastPratt 1408769 3 21 [2, 2, 2, 2, 2, 2, 2, 2, 5503] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5503

private theorem ecPrime2239 : Nat.Prime 2239 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime374701 : Nat.Prime 374701 := by norm_num

private theorem ecPrime89178839 : Nat.Prime 89178839 := by
  refine fastPratt 89178839 14 27 [2, 7, 17, 374701] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime374701

private theorem ecPrime1198028523127 : Nat.Prime 1198028523127 := by
  refine fastPratt 1198028523127 3 41 [2, 3, 2239, 89178839] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2239 | exact ecPrime89178839

private theorem ecPrime7013754820785997826038600770571092332627973967 : Nat.Prime 7013754820785997826038600770571092332627973967 := by
  refine partialOrder 7013754820785997826038600770571092332627973967 5935403014131660643867943230073400648426924969 307713124931600387079486 79 [2, 3, 3, 7, 1447, 1408769, 1198028523127] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1447 | exact ecPrime1408769 | exact ecPrime1198028523127

public theorem primeLeaf : Nat.Prime 7013754820785997826038600770571092332627973967 := ecPrime7013754820785997826038600770571092332627973967

end TailCertificate.DNew.P1714F4

public theorem TailCertificate.DNew.prime_7013754820785997826038600770571092332627973967 : Nat.Prime 7013754820785997826038600770571092332627973967 := TailCertificate.DNew.P1714F4.primeLeaf

#print axioms TailCertificate.DNew.prime_7013754820785997826038600770571092332627973967

