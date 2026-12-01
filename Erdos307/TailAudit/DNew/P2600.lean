module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2600F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime2791 : Nat.Prime 2791 := by norm_num

private theorem ecPrime121937 : Nat.Prime 121937 := by norm_num

private theorem ecPrime8848480343 : Nat.Prime 8848480343 := by
  refine fastPratt 8848480343 5 34 [2, 13, 2791, 121937] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime2791 | exact ecPrime121937

private theorem ecPrime8229086718991 : Nat.Prime 8229086718991 := by
  refine fastPratt 8229086718991 3 43 [2, 3, 5, 31, 8848480343] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime31 | exact ecPrime8848480343

private theorem ecPrime5513488101723971 : Nat.Prime 5513488101723971 := by
  refine fastPratt 5513488101723971 2 53 [2, 5, 67, 8229086718991] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime67 | exact ecPrime8229086718991

public theorem primeLeaf : Nat.Prime 5513488101723971 := ecPrime5513488101723971

end TailCertificate.DNew.P2600F0

public theorem TailCertificate.DNew.prime_5513488101723971 : Nat.Prime 5513488101723971 := TailCertificate.DNew.P2600F0.primeLeaf

#print axioms TailCertificate.DNew.prime_5513488101723971


namespace TailCertificate.DNew.P2600F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime463 : Nat.Prime 463 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime2063 : Nat.Prime 2063 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime43003 : Nat.Prime 43003 := by norm_num

private theorem ecPrime45411169 : Nat.Prime 45411169 := by
  refine fastPratt 45411169 7 26 [2, 2, 2, 2, 2, 3, 11, 43003] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime43003

private theorem ecPrime1907269099 : Nat.Prime 1907269099 := by
  refine fastPratt 1907269099 2 31 [2, 3, 7, 45411169] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime45411169

private theorem ecPrime80105302159 : Nat.Prime 80105302159 := by
  refine fastPratt 80105302159 3 37 [2, 3, 7, 1907269099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1907269099

private theorem ecPrime320395397616762425242952573933317 : Nat.Prime 320395397616762425242952573933317 := by
  refine partialOrder 320395397616762425242952573933317 287121669739559973367742258367800 215000328127529533068 68 [2, 2, 3, 3, 71, 509, 2063, 80105302159] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime509 | exact ecPrime2063 | exact ecPrime80105302159

private theorem ecPrime1281581590467049700971810295733269 : Nat.Prime 1281581590467049700971810295733269 := by
  refine fastPratt 1281581590467049700971810295733269 2 110 [2, 2, 320395397616762425242952573933317] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime320395397616762425242952573933317

private theorem ecPrime747649068246667454552934690324874469221 : Nat.Prime 747649068246667454552934690324874469221 := by
  refine fastPratt 747649068246667454552934690324874469221 6 130 [2, 2, 3, 3, 5, 7, 463, 1281581590467049700971810295733269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime463 | exact ecPrime1281581590467049700971810295733269

public theorem primeLeaf : Nat.Prime 747649068246667454552934690324874469221 := ecPrime747649068246667454552934690324874469221

end TailCertificate.DNew.P2600F1

public theorem TailCertificate.DNew.prime_747649068246667454552934690324874469221 : Nat.Prime 747649068246667454552934690324874469221 := TailCertificate.DNew.P2600F1.primeLeaf

#print axioms TailCertificate.DNew.prime_747649068246667454552934690324874469221


namespace TailCertificate.DNew.P2600F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime25037 : Nat.Prime 25037 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19013 : Nat.Prime 19013 := by norm_num

private theorem ecPrime2091431 : Nat.Prime 2091431 := by
  refine fastPratt 2091431 11 21 [2, 5, 11, 19013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime19013

private theorem ecPrime4182863 : Nat.Prime 4182863 := by
  refine fastPratt 4182863 5 22 [2, 2091431] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2091431

private theorem ecPrime58560083 : Nat.Prime 58560083 := by
  refine fastPratt 58560083 2 26 [2, 7, 4182863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime4182863

private theorem ecPrime757 : Nat.Prime 757 := by norm_num

private theorem ecPrime135101 : Nat.Prime 135101 := by norm_num

private theorem ecPrime35795009951 : Nat.Prime 35795009951 := by
  refine fastPratt 35795009951 7 36 [2, 5, 5, 7, 757, 135101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime757 | exact ecPrime135101

private theorem ecPrime159388200100032092236023271429581437495067161522239855278079 : Nat.Prime 159388200100032092236023271429581437495067161522239855278079 := by
  refine blsCheck 159388200100032092236023271429581437495067161522239855278079 12397685985255396537995510809659361275616892117939949886735 121862105036402992991697762 97114941085082260628690515 10732942 97114941085082260628690514 87 [2, 3, 3, 3, 43, 25037, 58560083, 35795009951] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime25037 | exact ecPrime58560083 | exact ecPrime35795009951

public theorem primeLeaf : Nat.Prime 159388200100032092236023271429581437495067161522239855278079 := ecPrime159388200100032092236023271429581437495067161522239855278079

end TailCertificate.DNew.P2600F2

public theorem TailCertificate.DNew.prime_159388200100032092236023271429581437495067161522239855278079 : Nat.Prime 159388200100032092236023271429581437495067161522239855278079 := TailCertificate.DNew.P2600F2.primeLeaf

#print axioms TailCertificate.DNew.prime_159388200100032092236023271429581437495067161522239855278079

