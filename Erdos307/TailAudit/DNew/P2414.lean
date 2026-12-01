module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2414F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime872621 : Nat.Prime 872621 := by norm_num

private theorem ecPrime6980969 : Nat.Prime 6980969 := by
  refine fastPratt 6980969 3 23 [2, 2, 2, 872621] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime872621

private theorem ecPrime9689584973 : Nat.Prime 9689584973 := by
  refine fastPratt 9689584973 2 34 [2, 2, 347, 6980969] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime347 | exact ecPrime6980969

public theorem primeLeaf : Nat.Prime 9689584973 := ecPrime9689584973

end TailCertificate.DNew.P2414F0

public theorem TailCertificate.DNew.prime_9689584973 : Nat.Prime 9689584973 := TailCertificate.DNew.P2414F0.primeLeaf

#print axioms TailCertificate.DNew.prime_9689584973


namespace TailCertificate.DNew.P2414F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime10949 : Nat.Prime 10949 := by norm_num

private theorem ecPrime1301 : Nat.Prime 1301 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime3833 : Nat.Prime 3833 := by norm_num

private theorem ecPrime2008493 : Nat.Prime 2008493 := by
  refine fastPratt 2008493 2 21 [2, 2, 131, 3833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime131 | exact ecPrime3833

private theorem ecPrime4180879028801 : Nat.Prime 4180879028801 := by
  refine fastPratt 4180879028801 3 42 [2, 2, 2, 2, 2, 2, 5, 5, 1301, 2008493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1301 | exact ecPrime2008493

private theorem ecPrime34515439142701980347 : Nat.Prime 34515439142701980347 := by
  refine fastPratt 34515439142701980347 2 65 [2, 13, 29, 10949, 4180879028801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime29 | exact ecPrime10949 | exact ecPrime4180879028801

private theorem ecPrime4832161479978277248581 : Nat.Prime 4832161479978277248581 := by
  refine fastPratt 4832161479978277248581 3 73 [2, 2, 5, 7, 34515439142701980347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime34515439142701980347

public theorem primeLeaf : Nat.Prime 4832161479978277248581 := ecPrime4832161479978277248581

end TailCertificate.DNew.P2414F1

public theorem TailCertificate.DNew.prime_4832161479978277248581 : Nat.Prime 4832161479978277248581 := TailCertificate.DNew.P2414F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4832161479978277248581


namespace TailCertificate.DNew.P2414F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime11119 : Nat.Prime 11119 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime14683 : Nat.Prime 14683 := by norm_num

private theorem ecPrime42617407501 : Nat.Prime 42617407501 := by
  refine fastPratt 42617407501 6 36 [2, 2, 3, 3, 3, 5, 5, 5, 5, 43, 14683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime43 | exact ecPrime14683

private theorem ecPrime189476993749447 : Nat.Prime 189476993749447 := by
  refine fastPratt 189476993749447 6 48 [2, 3, 3, 13, 19, 42617407501] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime19 | exact ecPrime42617407501

private theorem ecPrime363861427166971192894883449 : Nat.Prime 363861427166971192894883449 := by
  refine fastPratt 363861427166971192894883449 41 89 [2, 2, 2, 3, 7, 7, 11, 13, 13, 79, 11119, 189476993749447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime13 | exact ecPrime79 | exact ecPrime11119 | exact ecPrime189476993749447

public theorem primeLeaf : Nat.Prime 363861427166971192894883449 := ecPrime363861427166971192894883449

end TailCertificate.DNew.P2414F2

public theorem TailCertificate.DNew.prime_363861427166971192894883449 : Nat.Prime 363861427166971192894883449 := TailCertificate.DNew.P2414F2.primeLeaf

#print axioms TailCertificate.DNew.prime_363861427166971192894883449


namespace TailCertificate.DNew.P2414F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime39097 : Nat.Prime 39097 := by norm_num

private theorem ecPrime75731 : Nat.Prime 75731 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime863 : Nat.Prime 863 := by norm_num

private theorem ecPrime38303393 : Nat.Prime 38303393 := by
  refine fastPratt 38303393 3 26 [2, 2, 2, 2, 2, 19, 73, 863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime73 | exact ecPrime863

private theorem ecPrime1915169651 : Nat.Prime 1915169651 := by
  refine fastPratt 1915169651 2 31 [2, 5, 5, 38303393] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime38303393

private theorem ecPrime191587605515892507379 : Nat.Prime 191587605515892507379 := by
  refine blsCheck 191587605515892507379 66781227950617705188 11491017906 5181796207 1 5181796206 34 [2, 3, 1915169651] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1915169651

private theorem ecPrime38108635446779605746394490840871035803569950560047438361 : Nat.Prime 38108635446779605746394490840871035803569950560047438361 := by
  refine partialOrder 38108635446779605746394490840871035803569950560047438361 36983529371248067899149035885329219266145188597540708856 68071572229453271634917503050360 106 [2, 2, 2, 3, 5, 39097, 75731, 191587605515892507379] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime39097 | exact ecPrime75731 | exact ecPrime191587605515892507379

public theorem primeLeaf : Nat.Prime 38108635446779605746394490840871035803569950560047438361 := ecPrime38108635446779605746394490840871035803569950560047438361

end TailCertificate.DNew.P2414F3

public theorem TailCertificate.DNew.prime_38108635446779605746394490840871035803569950560047438361 : Nat.Prime 38108635446779605746394490840871035803569950560047438361 := TailCertificate.DNew.P2414F3.primeLeaf

#print axioms TailCertificate.DNew.prime_38108635446779605746394490840871035803569950560047438361

