module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0484F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime61979 : Nat.Prime 61979 := by norm_num

private theorem ecPrime2598407597 : Nat.Prime 2598407597 := by
  refine fastPratt 2598407597 2 32 [2, 2, 47, 223, 61979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime223 | exact ecPrime61979

public theorem primeLeaf : Nat.Prime 2598407597 := ecPrime2598407597

end TailCertificate.DNew.P0484F0

public theorem TailCertificate.DNew.prime_2598407597 : Nat.Prime 2598407597 := TailCertificate.DNew.P0484F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2598407597


namespace TailCertificate.DNew.P0484F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime2663 : Nat.Prime 2663 := by norm_num

private theorem ecPrime6670607287 : Nat.Prime 6670607287 := by
  refine fastPratt 6670607287 3 33 [2, 3, 7, 19, 43, 73, 2663] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime43 | exact ecPrime73 | exact ecPrime2663

public theorem primeLeaf : Nat.Prime 6670607287 := ecPrime6670607287

end TailCertificate.DNew.P0484F1

public theorem TailCertificate.DNew.prime_6670607287 : Nat.Prime 6670607287 := TailCertificate.DNew.P0484F1.primeLeaf

#print axioms TailCertificate.DNew.prime_6670607287


namespace TailCertificate.DNew.P0484F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime769 : Nat.Prime 769 := by norm_num

private theorem ecPrime941 : Nat.Prime 941 := by norm_num

private theorem ecPrime208960899073 : Nat.Prime 208960899073 := by
  refine fastPratt 208960899073 5 38 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 47, 769, 941] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime769 | exact ecPrime941

private theorem ecPrime2507530788877 : Nat.Prime 2507530788877 := by
  refine fastPratt 2507530788877 5 42 [2, 2, 3, 208960899073] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime208960899073

public theorem primeLeaf : Nat.Prime 2507530788877 := ecPrime2507530788877

end TailCertificate.DNew.P0484F2

public theorem TailCertificate.DNew.prime_2507530788877 : Nat.Prime 2507530788877 := TailCertificate.DNew.P0484F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2507530788877


namespace TailCertificate.DNew.P0484F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime2657 : Nat.Prime 2657 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime3555113 : Nat.Prime 3555113 := by
  refine fastPratt 3555113 3 22 [2, 2, 2, 11, 71, 569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime71 | exact ecPrime569

private theorem ecPrime959880511 : Nat.Prime 959880511 := by
  refine fastPratt 959880511 6 30 [2, 3, 3, 3, 5, 3555113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime3555113

private theorem ecPrime322519851697 : Nat.Prime 322519851697 := by
  refine fastPratt 322519851697 5 39 [2, 2, 2, 2, 3, 7, 959880511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime959880511

private theorem ecPrime185126394874079 : Nat.Prime 185126394874079 := by
  refine fastPratt 185126394874079 7 48 [2, 7, 41, 322519851697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime41 | exact ecPrime322519851697

private theorem ecPrime1967523324721711613 : Nat.Prime 1967523324721711613 := by
  refine fastPratt 1967523324721711613 2 61 [2, 2, 2657, 185126394874079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2657 | exact ecPrime185126394874079

private theorem ecPrime11805139948330269679 : Nat.Prime 11805139948330269679 := by
  refine fastPratt 11805139948330269679 6 64 [2, 3, 1967523324721711613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1967523324721711613

private theorem ecPrime118051399483302696791 : Nat.Prime 118051399483302696791 := by
  refine fastPratt 118051399483302696791 7 67 [2, 5, 11805139948330269679] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11805139948330269679

public theorem primeLeaf : Nat.Prime 118051399483302696791 := ecPrime118051399483302696791

end TailCertificate.DNew.P0484F3

public theorem TailCertificate.DNew.prime_118051399483302696791 : Nat.Prime 118051399483302696791 := TailCertificate.DNew.P0484F3.primeLeaf

#print axioms TailCertificate.DNew.prime_118051399483302696791


namespace TailCertificate.DNew.P0484F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime786937 : Nat.Prime 786937 := by norm_num

private theorem ecPrime416505581486642047429892887 : Nat.Prime 416505581486642047429892887 := by
  refine blsCheck 416505581486642047429892887 311585876429713669735487396 48391903878 39706704013 177858 39706704012 36 [2, 3, 37, 277, 786937] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime277 | exact ecPrime786937

public theorem primeLeaf : Nat.Prime 416505581486642047429892887 := ecPrime416505581486642047429892887

end TailCertificate.DNew.P0484F4

public theorem TailCertificate.DNew.prime_416505581486642047429892887 : Nat.Prime 416505581486642047429892887 := TailCertificate.DNew.P0484F4.primeLeaf

#print axioms TailCertificate.DNew.prime_416505581486642047429892887


namespace TailCertificate.DNew.P0484F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime10753 : Nat.Prime 10753 := by norm_num

private theorem ecPrime1289 : Nat.Prime 1289 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime627811 : Nat.Prime 627811 := by norm_num

private theorem ecPrime684313991 : Nat.Prime 684313991 := by
  refine fastPratt 684313991 7 30 [2, 5, 109, 627811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime109 | exact ecPrime627811

private theorem ecPrime3688014686137148219796149 : Nat.Prime 3688014686137148219796149 := by
  refine partialOrder 3688014686137148219796149 2144533637434354452683548 3528322937596 42 [2, 2, 1289, 684313991] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1289 | exact ecPrime684313991

private theorem ecPrime49968099619241271057409667648221 : Nat.Prime 49968099619241271057409667648221 := by
  refine fastPratt 49968099619241271057409667648221 6 106 [2, 2, 3, 3, 5, 7, 10753, 3688014686137148219796149] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime10753 | exact ecPrime3688014686137148219796149

public theorem primeLeaf : Nat.Prime 49968099619241271057409667648221 := ecPrime49968099619241271057409667648221

end TailCertificate.DNew.P0484F5

public theorem TailCertificate.DNew.prime_49968099619241271057409667648221 : Nat.Prime 49968099619241271057409667648221 := TailCertificate.DNew.P0484F5.primeLeaf

#print axioms TailCertificate.DNew.prime_49968099619241271057409667648221

