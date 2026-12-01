module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2706F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime124823 : Nat.Prime 124823 := by norm_num

private theorem ecPrime573119 : Nat.Prime 573119 := by norm_num

private theorem ecPrime1778466264995351831932667269 : Nat.Prime 1778466264995351831932667269 := by
  refine partialOrder 1778466264995351831932667269 1360594506454975386889230534 188003001758436 48 [2, 2, 3, 3, 73, 124823, 573119] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime124823 | exact ecPrime573119

public theorem primeLeaf : Nat.Prime 1778466264995351831932667269 := ecPrime1778466264995351831932667269

end TailCertificate.DNew.P2706F0

public theorem TailCertificate.DNew.prime_1778466264995351831932667269 : Nat.Prime 1778466264995351831932667269 := TailCertificate.DNew.P2706F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1778466264995351831932667269


namespace TailCertificate.DNew.P2706F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime26387 : Nat.Prime 26387 := by norm_num

private theorem ecPrime103409 : Nat.Prime 103409 := by norm_num

private theorem ecPrime1654075739672897902650874893708373 : Nat.Prime 1654075739672897902650874893708373 := by
  refine blsCheck 1654075739672897902650874893708373 1055659877265686551048331257567773 59364580824948 3676275812497 469354 3676275812496 46 [2, 2, 3, 7, 7, 37, 26387, 103409] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime37 | exact ecPrime26387 | exact ecPrime103409

public theorem primeLeaf : Nat.Prime 1654075739672897902650874893708373 := ecPrime1654075739672897902650874893708373

end TailCertificate.DNew.P2706F1

public theorem TailCertificate.DNew.prime_1654075739672897902650874893708373 : Nat.Prime 1654075739672897902650874893708373 := TailCertificate.DNew.P2706F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1654075739672897902650874893708373


namespace TailCertificate.DNew.P2706F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime521923 : Nat.Prime 521923 := by norm_num

private theorem ecPrime583229 : Nat.Prime 583229 := by norm_num

private theorem ecPrime235098062289474223137268700071597658609597873436397171 : Nat.Prime 235098062289474223137268700071597658609597873436397171 := by
  refine blsCheck 235098062289474223137268700071597658609597873436397171 210176321538671453188627760647803585377973030201596796 2390826467180585070 1551857985429088471 41129453572240708 1551857985429088470 62 [2, 3, 3, 5, 7, 7, 13, 137, 521923, 583229] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime13 | exact ecPrime137 | exact ecPrime521923 | exact ecPrime583229

public theorem primeLeaf : Nat.Prime 235098062289474223137268700071597658609597873436397171 := ecPrime235098062289474223137268700071597658609597873436397171

end TailCertificate.DNew.P2706F2

public theorem TailCertificate.DNew.prime_235098062289474223137268700071597658609597873436397171 : Nat.Prime 235098062289474223137268700071597658609597873436397171 := TailCertificate.DNew.P2706F2.primeLeaf

#print axioms TailCertificate.DNew.prime_235098062289474223137268700071597658609597873436397171

