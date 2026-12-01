module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1567F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime45389 : Nat.Prime 45389 := by norm_num

private theorem ecPrime1724783 : Nat.Prime 1724783 := by
  refine fastPratt 1724783 5 21 [2, 19, 45389] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime45389

public theorem primeLeaf : Nat.Prime 1724783 := ecPrime1724783

end TailCertificate.DNew.P1567F0

public theorem TailCertificate.DNew.prime_1724783 : Nat.Prime 1724783 := TailCertificate.DNew.P1567F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1724783


namespace TailCertificate.DNew.P1567F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime1627 : Nat.Prime 1627 := by norm_num

private theorem ecPrime19391 : Nat.Prime 19391 := by norm_num

private theorem ecPrime444131 : Nat.Prime 444131 := by norm_num

private theorem ecPrime56047834590269 : Nat.Prime 56047834590269 := by
  refine fastPratt 56047834590269 2 46 [2, 2, 1627, 19391, 444131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1627 | exact ecPrime19391 | exact ecPrime444131

public theorem primeLeaf : Nat.Prime 56047834590269 := ecPrime56047834590269

end TailCertificate.DNew.P1567F1

public theorem TailCertificate.DNew.prime_56047834590269 : Nat.Prime 56047834590269 := TailCertificate.DNew.P1567F1.primeLeaf

#print axioms TailCertificate.DNew.prime_56047834590269


namespace TailCertificate.DNew.P1567F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime3209 : Nat.Prime 3209 := by norm_num

private theorem ecPrime10454923 : Nat.Prime 10454923 := by
  refine fastPratt 10454923 3 24 [2, 3, 3, 181, 3209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime181 | exact ecPrime3209

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime739 : Nat.Prime 739 := by norm_num

private theorem ecPrime35973043 : Nat.Prime 35973043 := by
  refine fastPratt 35973043 2 26 [2, 3, 7, 19, 61, 739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime61 | exact ecPrime739

private theorem ecPrime743 : Nat.Prime 743 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime1987 : Nat.Prime 1987 := by norm_num

private theorem ecPrime2713514759 : Nat.Prime 2713514759 := by
  refine fastPratt 2713514759 7 32 [2, 743, 919, 1987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime743 | exact ecPrime919 | exact ecPrime1987

private theorem ecPrime571 : Nat.Prime 571 := by norm_num

private theorem ecPrime7669 : Nat.Prime 7669 := by norm_num

private theorem ecPrime78821983 : Nat.Prime 78821983 := by
  refine fastPratt 78821983 3 27 [2, 3, 3, 571, 7669] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime571 | exact ecPrime7669

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime98993 : Nat.Prime 98993 := by norm_num

private theorem ecPrime501894511 : Nat.Prime 501894511 := by
  refine fastPratt 501894511 6 29 [2, 3, 5, 13, 13, 98993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime98993

private theorem ecPrime118801 : Nat.Prime 118801 := by norm_num

private theorem ecPrime5702449 : Nat.Prime 5702449 := by
  refine fastPratt 5702449 31 23 [2, 2, 2, 2, 3, 118801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime118801

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime650927 : Nat.Prime 650927 := by norm_num

private theorem ecPrime266880071 : Nat.Prime 266880071 := by
  refine fastPratt 266880071 17 28 [2, 5, 41, 650927] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime41 | exact ecPrime650927

private theorem ecPrime3043739987987759 : Nat.Prime 3043739987987759 := by
  refine fastPratt 3043739987987759 7 52 [2, 5702449, 266880071] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5702449 | exact ecPrime266880071

private theorem ecPrime761478738145719829551661661689448265906648419159996264503594303 : Nat.Prime 761478738145719829551661661689448265906648419159996264503594303 := by
  refine partialOrder 761478738145719829551661661689448265906648419159996264503594303 117294177139012876447680446068603913535492126338941071046452312 2167403936219045826119321146804206 111 [2, 3, 3, 78821983, 501894511, 3043739987987759] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime78821983 | exact ecPrime501894511 | exact ecPrime3043739987987759

private theorem ecPrime7136255552003912344621865252556457004959313901166934031662764992425345047383595121929395155963 : Nat.Prime 7136255552003912344621865252556457004959313901166934031662764992425345047383595121929395155963 := by
  refine fastPratt 7136255552003912344621865252556457004959313901166934031662764992425345047383595121929395155963 2 312 [2, 11, 47, 83, 107, 10454923, 35973043, 2713514759, 761478738145719829551661661689448265906648419159996264503594303] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime47 | exact ecPrime83 | exact ecPrime107 | exact ecPrime10454923 | exact ecPrime35973043 | exact ecPrime2713514759 | exact ecPrime761478738145719829551661661689448265906648419159996264503594303

public theorem primeLeaf : Nat.Prime 7136255552003912344621865252556457004959313901166934031662764992425345047383595121929395155963 := ecPrime7136255552003912344621865252556457004959313901166934031662764992425345047383595121929395155963

end TailCertificate.DNew.P1567F2

public theorem TailCertificate.DNew.prime_7136255552003912344621865252556457004959313901166934031662764992425345047383595121929395155963 : Nat.Prime 7136255552003912344621865252556457004959313901166934031662764992425345047383595121929395155963 := TailCertificate.DNew.P1567F2.primeLeaf

#print axioms TailCertificate.DNew.prime_7136255552003912344621865252556457004959313901166934031662764992425345047383595121929395155963

