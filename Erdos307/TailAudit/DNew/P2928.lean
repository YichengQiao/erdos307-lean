module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2928F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime827 : Nat.Prime 827 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime689629 : Nat.Prime 689629 := by norm_num

private theorem ecPrime4947398447 : Nat.Prime 4947398447 := by
  refine fastPratt 4947398447 5 33 [2, 17, 211, 689629] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime211 | exact ecPrime689629

private theorem ecPrime551417241308833 : Nat.Prime 551417241308833 := by
  refine fastPratt 551417241308833 5 49 [2, 2, 2, 2, 2, 3, 3, 3, 3, 43, 4947398447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime4947398447

private theorem ecPrime14592705873996956513 : Nat.Prime 14592705873996956513 := by
  refine fastPratt 14592705873996956513 3 64 [2, 2, 2, 2, 2, 827, 551417241308833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime827 | exact ecPrime551417241308833

public theorem primeLeaf : Nat.Prime 14592705873996956513 := ecPrime14592705873996956513

end TailCertificate.DNew.P2928F0

public theorem TailCertificate.DNew.prime_14592705873996956513 : Nat.Prime 14592705873996956513 := TailCertificate.DNew.P2928F0.primeLeaf

#print axioms TailCertificate.DNew.prime_14592705873996956513


namespace TailCertificate.DNew.P2928F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime93911 : Nat.Prime 93911 := by norm_num

private theorem ecPrime206251 : Nat.Prime 206251 := by norm_num

private theorem ecPrime233239 : Nat.Prime 233239 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime60149 : Nat.Prime 60149 := by norm_num

private theorem ecPrime137239 : Nat.Prime 137239 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime25031 : Nat.Prime 25031 := by norm_num

private theorem ecPrime4705829 : Nat.Prime 4705829 := by
  refine fastPratt 4705829 2 23 [2, 2, 47, 25031] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime25031

private theorem ecPrime856460879 : Nat.Prime 856460879 := by
  refine fastPratt 856460879 7 30 [2, 7, 13, 4705829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime4705829

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime643 : Nat.Prime 643 := by norm_num

private theorem ecPrime3457 : Nat.Prime 3457 := by norm_num

private theorem ecPrime3826397928593 : Nat.Prime 3826397928593 := by
  refine fastPratt 3826397928593 3 42 [2, 2, 2, 2, 271, 397, 643, 3457] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime271 | exact ecPrime397 | exact ecPrime643 | exact ecPrime3457

private theorem ecPrime17830917803297892801646742680507959521854714544459401410737 : Nat.Prime 17830917803297892801646742680507959521854714544459401410737 := by
  refine blsCheck 17830917803297892801646742680507959521854714544459401410737 17214105954156951695557294640218532009131366608811935414478 367041934932572481483664 265751122068843078916883 132355601669 265751122068843078916882 79 [2, 2, 2, 2, 7, 856460879, 3826397928593] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime856460879 | exact ecPrime3826397928593

private theorem ecPrime286138248809126094789262211891248367818182709456296506719093410672500809 : Nat.Prime 286138248809126094789262211891248367818182709456296506719093410672500809 := by
  refine fastPratt 286138248809126094789262211891248367818182709456296506719093410672500809 11 238 [2, 2, 2, 3, 3, 3, 3, 3, 60149, 137239, 17830917803297892801646742680507959521854714544459401410737] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime60149 | exact ecPrime137239 | exact ecPrime17830917803297892801646742680507959521854714544459401410737

private theorem ecPrime22318783407111835393562452527517372689818251337591127524089286032455063103 : Nat.Prime 22318783407111835393562452527517372689818251337591127524089286032455063103 := by
  refine fastPratt 22318783407111835393562452527517372689818251337591127524089286032455063103 3 244 [2, 3, 13, 286138248809126094789262211891248367818182709456296506719093410672500809] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime286138248809126094789262211891248367818182709456296506719093410672500809

private theorem ecPrime4839778140777914957683960430667777844078026610928216311142742547254410782820307498024808177 : Nat.Prime 4839778140777914957683960430667777844078026610928216311142742547254410782820307498024808177 := by
  refine fastPratt 4839778140777914957683960430667777844078026610928216311142742547254410782820307498024808177 7 302 [2, 2, 2, 2, 3, 93911, 206251, 233239, 22318783407111835393562452527517372689818251337591127524089286032455063103] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime93911 | exact ecPrime206251 | exact ecPrime233239 | exact ecPrime22318783407111835393562452527517372689818251337591127524089286032455063103

public theorem primeLeaf : Nat.Prime 4839778140777914957683960430667777844078026610928216311142742547254410782820307498024808177 := ecPrime4839778140777914957683960430667777844078026610928216311142742547254410782820307498024808177

end TailCertificate.DNew.P2928F1

public theorem TailCertificate.DNew.prime_4839778140777914957683960430667777844078026610928216311142742547254410782820307498024808177 : Nat.Prime 4839778140777914957683960430667777844078026610928216311142742547254410782820307498024808177 := TailCertificate.DNew.P2928F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4839778140777914957683960430667777844078026610928216311142742547254410782820307498024808177

