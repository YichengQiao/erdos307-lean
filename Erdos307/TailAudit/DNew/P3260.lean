module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3260F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime30253 : Nat.Prime 30253 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime854149 : Nat.Prime 854149 := by norm_num

private theorem ecPrime111039371 : Nat.Prime 111039371 := by
  refine fastPratt 111039371 2 27 [2, 5, 13, 854149] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime854149

private theorem ecPrime16286066468406858399083 : Nat.Prime 16286066468406858399083 := by
  refine blsCheck 16286066468406858399083 15792745036299419872909 222078742 28325773 330219 28325772 28 [2, 111039371] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime111039371

private theorem ecPrime818871337059800486039075194339 : Nat.Prime 818871337059800486039075194339 := by
  refine fastPratt 818871337059800486039075194339 3 100 [2, 3, 277, 30253, 16286066468406858399083] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime277 | exact ecPrime30253 | exact ecPrime16286066468406858399083

public theorem primeLeaf : Nat.Prime 818871337059800486039075194339 := ecPrime818871337059800486039075194339

end TailCertificate.DNew.P3260F0

public theorem TailCertificate.DNew.prime_818871337059800486039075194339 : Nat.Prime 818871337059800486039075194339 := TailCertificate.DNew.P3260F0.primeLeaf

#print axioms TailCertificate.DNew.prime_818871337059800486039075194339


namespace TailCertificate.DNew.P3260F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime3541 : Nat.Prime 3541 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime307 : Nat.Prime 307 := by norm_num

private theorem ecPrime41117 : Nat.Prime 41117 := by norm_num

private theorem ecPrime32036968423 : Nat.Prime 32036968423 := by
  refine fastPratt 32036968423 3 35 [2, 3, 3, 3, 47, 307, 41117] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime307 | exact ecPrime41117

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime42293 : Nat.Prime 42293 := by norm_num

private theorem ecPrime963614652918660615091 : Nat.Prime 963614652918660615091 := by
  refine blsCheck 963614652918660615091 543055220364426720044 227113410 173101639 18681 173101638 28 [2, 3, 5, 179, 42293] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime179 | exact ecPrime42293

private theorem ecPrime542275585298369540981245080922214352383891307713162823023031680742422766461101537 : Nat.Prime 542275585298369540981245080922214352383891307713162823023031680742422766461101537 := by
  refine blsCheck 542275585298369540981245080922214352383891307713162823023031680742422766461101537 253743674356562445517032845350297568529489372635872478650464271365299403965962853 10494263587847100175427762308354244448 1341675451266782640470095935341504413 4923978 1341675451266782640470095935341504412 123 [2, 2, 2, 2, 2, 3, 3541, 32036968423, 963614652918660615091] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3541 | exact ecPrime32036968423 | exact ecPrime963614652918660615091

public theorem primeLeaf : Nat.Prime 542275585298369540981245080922214352383891307713162823023031680742422766461101537 := ecPrime542275585298369540981245080922214352383891307713162823023031680742422766461101537

end TailCertificate.DNew.P3260F1

public theorem TailCertificate.DNew.prime_542275585298369540981245080922214352383891307713162823023031680742422766461101537 : Nat.Prime 542275585298369540981245080922214352383891307713162823023031680742422766461101537 := TailCertificate.DNew.P3260F1.primeLeaf

#print axioms TailCertificate.DNew.prime_542275585298369540981245080922214352383891307713162823023031680742422766461101537

