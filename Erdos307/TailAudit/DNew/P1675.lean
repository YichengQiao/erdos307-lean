module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1675F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime51383 : Nat.Prime 51383 := by norm_num

public theorem primeLeaf : Nat.Prime 51383 := ecPrime51383

end TailCertificate.DNew.P1675F0

public theorem TailCertificate.DNew.prime_51383 : Nat.Prime 51383 := TailCertificate.DNew.P1675F0.primeLeaf

#print axioms TailCertificate.DNew.prime_51383


namespace TailCertificate.DNew.P1675F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime43283 : Nat.Prime 43283 := by norm_num

private theorem ecPrime18178861 : Nat.Prime 18178861 := by
  refine fastPratt 18178861 2 25 [2, 2, 3, 5, 7, 43283] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime43283

private theorem ecPrime290861777 : Nat.Prime 290861777 := by
  refine fastPratt 290861777 3 29 [2, 2, 2, 2, 18178861] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime18178861

public theorem primeLeaf : Nat.Prime 290861777 := ecPrime290861777

end TailCertificate.DNew.P1675F1

public theorem TailCertificate.DNew.prime_290861777 : Nat.Prime 290861777 := TailCertificate.DNew.P1675F1.primeLeaf

#print axioms TailCertificate.DNew.prime_290861777


namespace TailCertificate.DNew.P1675F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime308849 : Nat.Prime 308849 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime349 : Nat.Prime 349 := by norm_num

private theorem ecPrime5643331 : Nat.Prime 5643331 := by
  refine fastPratt 5643331 2 23 [2, 3, 5, 7, 7, 11, 349] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime349

private theorem ecPrime67719973 : Nat.Prime 67719973 := by
  refine fastPratt 67719973 5 27 [2, 2, 3, 5643331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5643331

private theorem ecPrime15226299045104057 : Nat.Prime 15226299045104057 := by
  refine fastPratt 15226299045104057 3 54 [2, 2, 2, 7, 13, 308849, 67719973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime308849 | exact ecPrime67719973

public theorem primeLeaf : Nat.Prime 15226299045104057 := ecPrime15226299045104057

end TailCertificate.DNew.P1675F2

public theorem TailCertificate.DNew.prime_15226299045104057 : Nat.Prime 15226299045104057 := TailCertificate.DNew.P1675F2.primeLeaf

#print axioms TailCertificate.DNew.prime_15226299045104057


namespace TailCertificate.DNew.P1675F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime467 : Nat.Prime 467 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime264464531 : Nat.Prime 264464531 := by
  refine fastPratt 264464531 7 28 [2, 5, 11, 37, 181, 359] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime37 | exact ecPrime181 | exact ecPrime359

private theorem ecPrime141418832920719943 : Nat.Prime 141418832920719943 := by
  refine fastPratt 141418832920719943 3 57 [2, 3, 7, 137, 199, 467, 264464531] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime137 | exact ecPrime199 | exact ecPrime467 | exact ecPrime264464531

public theorem primeLeaf : Nat.Prime 141418832920719943 := ecPrime141418832920719943

end TailCertificate.DNew.P1675F3

public theorem TailCertificate.DNew.prime_141418832920719943 : Nat.Prime 141418832920719943 := TailCertificate.DNew.P1675F3.primeLeaf

#print axioms TailCertificate.DNew.prime_141418832920719943


namespace TailCertificate.DNew.P1675F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime6373 : Nat.Prime 6373 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime857 : Nat.Prime 857 := by norm_num

private theorem ecPrime4813 : Nat.Prime 4813 := by norm_num

private theorem ecPrime40166727859 : Nat.Prime 40166727859 := by
  refine fastPratt 40166727859 2 36 [2, 3, 3, 541, 857, 4813] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime541 | exact ecPrime857 | exact ecPrime4813

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime659 : Nat.Prime 659 := by norm_num

private theorem ecPrime983 : Nat.Prime 983 := by norm_num

private theorem ecPrime186565537 : Nat.Prime 186565537 := by
  refine fastPratt 186565537 5 28 [2, 2, 2, 2, 2, 3, 3, 659, 983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime659 | exact ecPrime983

private theorem ecPrime1865655371 : Nat.Prime 1865655371 := by
  refine fastPratt 1865655371 2 31 [2, 5, 186565537] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime186565537

private theorem ecPrime33581796679 : Nat.Prime 33581796679 := by
  refine fastPratt 33581796679 3 35 [2, 3, 3, 1865655371] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1865655371

private theorem ecPrime2027 : Nat.Prime 2027 := by norm_num

private theorem ecPrime61813 : Nat.Prime 61813 := by norm_num

private theorem ecPrime4051 : Nat.Prime 4051 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime307 : Nat.Prime 307 := by norm_num

private theorem ecPrime2086444717722311553619 : Nat.Prime 2086444717722311553619 := by
  refine blsCheck 2086444717722311553619 613339048653670119930 67857438 46039427 453118 46039426 27 [2, 3, 11, 17, 197, 307] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime17 | exact ecPrime197 | exact ecPrime307

private theorem ecPrime38947680237280131549898301953 : Nat.Prime 38947680237280131549898301953 := by
  refine fastPratt 38947680237280131549898301953 5 95 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 4051, 2086444717722311553619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4051 | exact ecPrime2086444717722311553619

private theorem ecPrime175678116728172568409450224734636214909 : Nat.Prime 175678116728172568409450224734636214909 := by
  refine fastPratt 175678116728172568409450224734636214909 6 128 [2, 2, 3, 3, 2027, 61813, 38947680237280131549898301953] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2027 | exact ecPrime61813 | exact ecPrime38947680237280131549898301953

private theorem ecPrime1756781167281725684094502247346362149091 : Nat.Prime 1756781167281725684094502247346362149091 := by
  refine fastPratt 1756781167281725684094502247346362149091 2 131 [2, 5, 175678116728172568409450224734636214909] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime175678116728172568409450224734636214909

private theorem ecPrime42595016673727165703640933775691940908336472494865659 : Nat.Prime 42595016673727165703640933775691940908336472494865659 := by
  refine fastPratt 42595016673727165703640933775691940908336472494865659 2 175 [2, 19, 19, 33581796679, 1756781167281725684094502247346362149091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime33581796679 | exact ecPrime1756781167281725684094502247346362149091

private theorem ecPrime21807162536988839699587547138836275695369880886172251941876328756427 : Nat.Prime 21807162536988839699587547138836275695369880886172251941876328756427 := by
  refine fastPratt 21807162536988839699587547138836275695369880886172251941876328756427 2 224 [2, 6373, 40166727859, 42595016673727165703640933775691940908336472494865659] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime6373 | exact ecPrime40166727859 | exact ecPrime42595016673727165703640933775691940908336472494865659

public theorem primeLeaf : Nat.Prime 21807162536988839699587547138836275695369880886172251941876328756427 := ecPrime21807162536988839699587547138836275695369880886172251941876328756427

end TailCertificate.DNew.P1675F4

public theorem TailCertificate.DNew.prime_21807162536988839699587547138836275695369880886172251941876328756427 : Nat.Prime 21807162536988839699587547138836275695369880886172251941876328756427 := TailCertificate.DNew.P1675F4.primeLeaf

#print axioms TailCertificate.DNew.prime_21807162536988839699587547138836275695369880886172251941876328756427

