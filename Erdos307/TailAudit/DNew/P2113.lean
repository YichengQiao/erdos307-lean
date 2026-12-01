module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2113F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime64223 : Nat.Prime 64223 := by norm_num

private theorem ecPrime3981827 : Nat.Prime 3981827 := by
  refine fastPratt 3981827 2 22 [2, 31, 64223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime64223

public theorem primeLeaf : Nat.Prime 3981827 := ecPrime3981827

end TailCertificate.DNew.P2113F0

public theorem TailCertificate.DNew.prime_3981827 : Nat.Prime 3981827 := TailCertificate.DNew.P2113F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3981827


namespace TailCertificate.DNew.P2113F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime953 : Nat.Prime 953 := by norm_num

private theorem ecPrime2749 : Nat.Prime 2749 := by norm_num

private theorem ecPrime4129 : Nat.Prime 4129 := by norm_num

private theorem ecPrime4370125292453 : Nat.Prime 4370125292453 := by
  refine fastPratt 4370125292453 2 42 [2, 2, 101, 953, 2749, 4129] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime953 | exact ecPrime2749 | exact ecPrime4129

public theorem primeLeaf : Nat.Prime 4370125292453 := ecPrime4370125292453

end TailCertificate.DNew.P2113F1

public theorem TailCertificate.DNew.prime_4370125292453 : Nat.Prime 4370125292453 := TailCertificate.DNew.P2113F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4370125292453


namespace TailCertificate.DNew.P2113F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5351 : Nat.Prime 5351 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime154873 : Nat.Prime 154873 := by norm_num

private theorem ecPrime32523331 : Nat.Prime 32523331 := by
  refine fastPratt 32523331 2 25 [2, 3, 5, 7, 154873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime154873

private theorem ecPrime4524840948707 : Nat.Prime 4524840948707 := by
  refine fastPratt 4524840948707 2 43 [2, 13, 5351, 32523331] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime5351 | exact ecPrime32523331

public theorem primeLeaf : Nat.Prime 4524840948707 := ecPrime4524840948707

end TailCertificate.DNew.P2113F2

public theorem TailCertificate.DNew.prime_4524840948707 : Nat.Prime 4524840948707 := TailCertificate.DNew.P2113F2.primeLeaf

#print axioms TailCertificate.DNew.prime_4524840948707


namespace TailCertificate.DNew.P2113F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime929 : Nat.Prime 929 := by norm_num

private theorem ecPrime6337 : Nat.Prime 6337 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime439 : Nat.Prime 439 := by norm_num

private theorem ecPrime9531569 : Nat.Prime 9531569 := by
  refine fastPratt 9531569 3 24 [2, 2, 2, 2, 23, 59, 439] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime59 | exact ecPrime439

private theorem ecPrime69275815359484902985130834791 : Nat.Prime 69275815359484902985130834791 := by
  refine partialOrder 69275815359484902985130834791 5412133896605861936754787260 15150521477034990 54 [2, 3, 3, 3, 5, 929, 6337, 9531569] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime929 | exact ecPrime6337 | exact ecPrime9531569

public theorem primeLeaf : Nat.Prime 69275815359484902985130834791 := ecPrime69275815359484902985130834791

end TailCertificate.DNew.P2113F3

public theorem TailCertificate.DNew.prime_69275815359484902985130834791 : Nat.Prime 69275815359484902985130834791 := TailCertificate.DNew.P2113F3.primeLeaf

#print axioms TailCertificate.DNew.prime_69275815359484902985130834791


namespace TailCertificate.DNew.P2113F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime411923 : Nat.Prime 411923 := by norm_num

private theorem ecPrime20596151 : Nat.Prime 20596151 := by
  refine fastPratt 20596151 7 25 [2, 5, 5, 411923] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime411923

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1033 : Nat.Prime 1033 := by norm_num

private theorem ecPrime2017 : Nat.Prime 2017 := by norm_num

private theorem ecPrime159563 : Nat.Prime 159563 := by norm_num

private theorem ecPrime30596725592957889646622914608097896124750873 : Nat.Prime 30596725592957889646622914608097896124750873 := by
  refine blsCheck 30596725592957889646622914608097896124750873 28582127715679897923160358363617189042613601 390972070759368 205076631729547 200162852982874 205076631729545 49 [2, 2, 2, 3, 7, 7, 1033, 2017, 159563] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1033 | exact ecPrime2017 | exact ecPrime159563

private theorem ecPrime84443420576028781061626413370017672243269631570436283 : Nat.Prime 84443420576028781061626413370017672243269631570436283 := by
  refine fastPratt 84443420576028781061626413370017672243269631570436283 2 176 [2, 67, 20596151, 30596725592957889646622914608097896124750873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime20596151 | exact ecPrime30596725592957889646622914608097896124750873

public theorem primeLeaf : Nat.Prime 84443420576028781061626413370017672243269631570436283 := ecPrime84443420576028781061626413370017672243269631570436283

end TailCertificate.DNew.P2113F4

public theorem TailCertificate.DNew.prime_84443420576028781061626413370017672243269631570436283 : Nat.Prime 84443420576028781061626413370017672243269631570436283 := TailCertificate.DNew.P2113F4.primeLeaf

#print axioms TailCertificate.DNew.prime_84443420576028781061626413370017672243269631570436283

