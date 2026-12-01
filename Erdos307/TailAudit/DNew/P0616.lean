module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0616F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime4871 : Nat.Prime 4871 := by norm_num

public theorem primeLeaf : Nat.Prime 4871 := ecPrime4871

end TailCertificate.DNew.P0616F0

public theorem TailCertificate.DNew.prime_4871 : Nat.Prime 4871 := TailCertificate.DNew.P0616F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4871


namespace TailCertificate.DNew.P0616F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1201 : Nat.Prime 1201 := by norm_num

private theorem ecPrime6089 : Nat.Prime 6089 := by norm_num

private theorem ecPrime49279 : Nat.Prime 49279 := by norm_num

private theorem ecPrime168654029090509 : Nat.Prime 168654029090509 := by
  refine fastPratt 168654029090509 2 48 [2, 2, 3, 3, 13, 1201, 6089, 49279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1201 | exact ecPrime6089 | exact ecPrime49279

public theorem primeLeaf : Nat.Prime 168654029090509 := ecPrime168654029090509

end TailCertificate.DNew.P0616F1

public theorem TailCertificate.DNew.prime_168654029090509 : Nat.Prime 168654029090509 := TailCertificate.DNew.P0616F1.primeLeaf

#print axioms TailCertificate.DNew.prime_168654029090509


namespace TailCertificate.DNew.P0616F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime363157 : Nat.Prime 363157 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime461 : Nat.Prime 461 := by norm_num

private theorem ecPrime571 : Nat.Prime 571 := by norm_num

private theorem ecPrime1999 : Nat.Prime 1999 := by norm_num

private theorem ecPrime22100348299 : Nat.Prime 22100348299 := by
  refine fastPratt 22100348299 7 35 [2, 3, 7, 461, 571, 1999] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime461 | exact ecPrime571 | exact ecPrime1999

private theorem ecPrime6895308669289 : Nat.Prime 6895308669289 := by
  refine fastPratt 6895308669289 11 43 [2, 2, 2, 3, 13, 22100348299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime22100348299

private theorem ecPrime10016318441651941493 : Nat.Prime 10016318441651941493 := by
  refine fastPratt 10016318441651941493 2 64 [2, 2, 363157, 6895308669289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime363157 | exact ecPrime6895308669289

public theorem primeLeaf : Nat.Prime 10016318441651941493 := ecPrime10016318441651941493

end TailCertificate.DNew.P0616F2

public theorem TailCertificate.DNew.prime_10016318441651941493 : Nat.Prime 10016318441651941493 := TailCertificate.DNew.P0616F2.primeLeaf

#print axioms TailCertificate.DNew.prime_10016318441651941493


namespace TailCertificate.DNew.P0616F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime17579 : Nat.Prime 17579 := by norm_num

private theorem ecPrime20461957 : Nat.Prime 20461957 := by
  refine fastPratt 20461957 2 25 [2, 2, 3, 97, 17579] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime17579

private theorem ecPrime1555108733 : Nat.Prime 1555108733 := by
  refine fastPratt 1555108733 2 31 [2, 2, 19, 20461957] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime20461957

private theorem ecPrime158621090767 : Nat.Prime 158621090767 := by
  refine fastPratt 158621090767 3 38 [2, 3, 17, 1555108733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime1555108733

private theorem ecPrime932983113127009675181257803973 : Nat.Prime 932983113127009675181257803973 := by
  refine blsCheck 932983113127009675181257803973 753101814483388110671447535879 100883013727812 67814284316789 91 67814284316788 47 [2, 2, 3, 53, 158621090767] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime158621090767

public theorem primeLeaf : Nat.Prime 932983113127009675181257803973 := ecPrime932983113127009675181257803973

end TailCertificate.DNew.P0616F3

public theorem TailCertificate.DNew.prime_932983113127009675181257803973 : Nat.Prime 932983113127009675181257803973 := TailCertificate.DNew.P0616F3.primeLeaf

#print axioms TailCertificate.DNew.prime_932983113127009675181257803973


namespace TailCertificate.DNew.P0616F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime208961 : Nat.Prime 208961 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31973 : Nat.Prime 31973 := by norm_num

private theorem ecPrime15538879 : Nat.Prime 15538879 := by
  refine fastPratt 15538879 3 24 [2, 3, 3, 3, 3, 3, 31973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31973

private theorem ecPrime211642268380433026381442462433778808053224713 : Nat.Prime 211642268380433026381442462433778808053224713 := by
  refine blsCheck 211642268380433026381442462433778808053224713 165461303178685523682686100609099190976200735 127828671341697592 376154253126487 12952269072 376154253126486 57 [2, 2, 2, 7, 19, 37, 208961, 15538879] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime37 | exact ecPrime208961 | exact ecPrime15538879

public theorem primeLeaf : Nat.Prime 211642268380433026381442462433778808053224713 := ecPrime211642268380433026381442462433778808053224713

end TailCertificate.DNew.P0616F4

public theorem TailCertificate.DNew.prime_211642268380433026381442462433778808053224713 : Nat.Prime 211642268380433026381442462433778808053224713 := TailCertificate.DNew.P0616F4.primeLeaf

#print axioms TailCertificate.DNew.prime_211642268380433026381442462433778808053224713

