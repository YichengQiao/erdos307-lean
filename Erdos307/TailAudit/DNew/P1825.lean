module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1825F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime3783041 : Nat.Prime 3783041 := by
  refine fastPratt 3783041 6 22 [2, 2, 2, 2, 2, 2, 2, 5, 23, 257] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime257

public theorem primeLeaf : Nat.Prime 3783041 := ecPrime3783041

end TailCertificate.DNew.P1825F0

public theorem TailCertificate.DNew.prime_3783041 : Nat.Prime 3783041 := TailCertificate.DNew.P1825F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3783041


namespace TailCertificate.DNew.P1825F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime519797 : Nat.Prime 519797 := by norm_num

private theorem ecPrime2385297501057747794319756781 : Nat.Prime 2385297501057747794319756781 := by
  refine blsCheck 2385297501057747794319756781 320658832081170644794615912 957746764380 388884517981 2600 388884517980 40 [2, 2, 3, 5, 7, 41, 107, 519797] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime41 | exact ecPrime107 | exact ecPrime519797

public theorem primeLeaf : Nat.Prime 2385297501057747794319756781 := ecPrime2385297501057747794319756781

end TailCertificate.DNew.P1825F1

public theorem TailCertificate.DNew.prime_2385297501057747794319756781 : Nat.Prime 2385297501057747794319756781 := TailCertificate.DNew.P1825F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2385297501057747794319756781


namespace TailCertificate.DNew.P1825F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime41579 : Nat.Prime 41579 := by norm_num

private theorem ecPrime159911 : Nat.Prime 159911 := by norm_num

private theorem ecPrime30702913 : Nat.Prime 30702913 := by
  refine fastPratt 30702913 5 25 [2, 2, 2, 2, 2, 2, 3, 159911] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime159911

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime6037 : Nat.Prime 6037 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime16529 : Nat.Prime 16529 := by norm_num

private theorem ecPrime205589 : Nat.Prime 205589 := by norm_num

private theorem ecPrime54370889297 : Nat.Prime 54370889297 := by
  refine fastPratt 54370889297 3 36 [2, 2, 2, 2, 16529, 205589] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime16529 | exact ecPrime205589

private theorem ecPrime38820814958059 : Nat.Prime 38820814958059 := by
  refine fastPratt 38820814958059 2 46 [2, 3, 7, 17, 54370889297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime54370889297

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime12037 : Nat.Prime 12037 := by norm_num

private theorem ecPrime11387003 : Nat.Prime 11387003 := by
  refine fastPratt 11387003 5 24 [2, 11, 43, 12037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime43 | exact ecPrime12037

private theorem ecPrime409932109 : Nat.Prime 409932109 := by
  refine fastPratt 409932109 2 29 [2, 2, 3, 3, 11387003] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11387003

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime2003 : Nat.Prime 2003 := by norm_num

private theorem ecPrime22853035725497269756057716097 : Nat.Prime 22853035725497269756057716097 := by
  refine blsCheck 22853035725497269756057716097 20355434247706414085629218416 279101417088 217551394231 293372 217551394230 39 [2, 2, 2, 2, 2, 2, 2, 3, 13, 103, 271, 2003] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime103 | exact ecPrime271 | exact ecPrime2003

private theorem ecPrime281045793960163225945279652560993757191 : Nat.Prime 281045793960163225945279652560993757191 := by
  refine fastPratt 281045793960163225945279652560993757191 7 128 [2, 3, 5, 409932109, 22853035725497269756057716097] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime409932109 | exact ecPrime22853035725497269756057716097

private theorem ecPrime3425044810855520319702592067102730023473256266367218893557 : Nat.Prime 3425044810855520319702592067102730023473256266367218893557 := by
  refine fastPratt 3425044810855520319702592067102730023473256266367218893557 2 192 [2, 2, 13, 6037, 38820814958059, 281045793960163225945279652560993757191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime6037 | exact ecPrime38820814958059 | exact ecPrime281045793960163225945279652560993757191

private theorem ecPrime20550268865133121918215552402616380140839537598203313361343 : Nat.Prime 20550268865133121918215552402616380140839537598203313361343 := by
  refine fastPratt 20550268865133121918215552402616380140839537598203313361343 3 194 [2, 3, 3425044810855520319702592067102730023473256266367218893557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3425044810855520319702592067102730023473256266367218893557

private theorem ecPrime17786922966497583752760494001785470426035721116456671305176989321013203359 : Nat.Prime 17786922966497583752760494001785470426035721116456671305176989321013203359 := by
  refine fastPratt 17786922966497583752760494001785470426035721116456671305176989321013203359 6 244 [2, 3, 113, 41579, 30702913, 20550268865133121918215552402616380140839537598203313361343] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime113 | exact ecPrime41579 | exact ecPrime30702913 | exact ecPrime20550268865133121918215552402616380140839537598203313361343

public theorem primeLeaf : Nat.Prime 17786922966497583752760494001785470426035721116456671305176989321013203359 := ecPrime17786922966497583752760494001785470426035721116456671305176989321013203359

end TailCertificate.DNew.P1825F2

public theorem TailCertificate.DNew.prime_17786922966497583752760494001785470426035721116456671305176989321013203359 : Nat.Prime 17786922966497583752760494001785470426035721116456671305176989321013203359 := TailCertificate.DNew.P1825F2.primeLeaf

#print axioms TailCertificate.DNew.prime_17786922966497583752760494001785470426035721116456671305176989321013203359

