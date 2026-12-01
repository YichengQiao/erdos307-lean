module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0899F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime995173 : Nat.Prime 995173 := by norm_num

private theorem ecPrime1338915705931 : Nat.Prime 1338915705931 := by
  refine fastPratt 1338915705931 17 41 [2, 3, 3, 3, 3, 5, 11, 151, 995173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime151 | exact ecPrime995173

private theorem ecPrime7149809869671541 : Nat.Prime 7149809869671541 := by
  refine fastPratt 7149809869671541 2 53 [2, 2, 3, 5, 89, 1338915705931] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime89 | exact ecPrime1338915705931

public theorem primeLeaf : Nat.Prime 7149809869671541 := ecPrime7149809869671541

end TailCertificate.DNew.P0899F0

public theorem TailCertificate.DNew.prime_7149809869671541 : Nat.Prime 7149809869671541 := TailCertificate.DNew.P0899F0.primeLeaf

#print axioms TailCertificate.DNew.prime_7149809869671541


namespace TailCertificate.DNew.P0899F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime553733 : Nat.Prime 553733 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime37003 : Nat.Prime 37003 := by norm_num

private theorem ecPrime9102739 : Nat.Prime 9102739 := by
  refine fastPratt 9102739 7 24 [2, 3, 41, 37003] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime37003

private theorem ecPrime736189395168285399546331614468427 : Nat.Prime 736189395168285399546331614468427 := by
  refine blsCheck 736189395168285399546331614468427 457748287551361973431456953075162 30242921848122 7587283650433 804900 7587283650432 45 [2, 3, 553733, 9102739] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime553733 | exact ecPrime9102739

private theorem ecPrime735360445909325910186442445070535551199 : Nat.Prime 735360445909325910186442445070535551199 := by
  refine fastPratt 735360445909325910186442445070535551199 3 130 [2, 3, 3, 211, 263, 736189395168285399546331614468427] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime211 | exact ecPrime263 | exact ecPrime736189395168285399546331614468427

public theorem primeLeaf : Nat.Prime 735360445909325910186442445070535551199 := ecPrime735360445909325910186442445070535551199

end TailCertificate.DNew.P0899F1

public theorem TailCertificate.DNew.prime_735360445909325910186442445070535551199 : Nat.Prime 735360445909325910186442445070535551199 := TailCertificate.DNew.P0899F1.primeLeaf

#print axioms TailCertificate.DNew.prime_735360445909325910186442445070535551199


namespace TailCertificate.DNew.P0899F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime461 : Nat.Prime 461 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime557 : Nat.Prime 557 := by norm_num

private theorem ecPrime58215413 : Nat.Prime 58215413 := by
  refine fastPratt 58215413 2 26 [2, 2, 17, 29, 53, 557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime29 | exact ecPrime53 | exact ecPrime557

private theorem ecPrime2561478173 : Nat.Prime 2561478173 := by
  refine fastPratt 2561478173 2 32 [2, 2, 11, 58215413] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime58215413

private theorem ecPrime394401040209503 : Nat.Prime 394401040209503 := by
  refine fastPratt 394401040209503 5 49 [2, 167, 461, 2561478173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime167 | exact ecPrime461 | exact ecPrime2561478173

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime145253 : Nat.Prime 145253 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime4423 : Nat.Prime 4423 := by norm_num

private theorem ecPrime2857259 : Nat.Prime 2857259 := by
  refine fastPratt 2857259 2 22 [2, 17, 19, 4423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime19 | exact ecPrime4423

private theorem ecPrime13758722638286240325434084326919345849 : Nat.Prime 13758722638286240325434084326919345849 := by
  refine blsCheck 13758722638286240325434084326919345849 11963892273522497668499589491377077475 501350733364616 149013891246047 54738741 149013891246046 49 [2, 2, 2, 151, 145253, 2857259] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime151 | exact ecPrime145253 | exact ecPrime2857259

private theorem ecPrime11916494127005110953362331643077498901086475214793091213 : Nat.Prime 11916494127005110953362331643077498901086475214793091213 := by
  refine fastPratt 11916494127005110953362331643077498901086475214793091213 2 183 [2, 2, 3, 3, 61, 394401040209503, 13758722638286240325434084326919345849] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime394401040209503 | exact ecPrime13758722638286240325434084326919345849

public theorem primeLeaf : Nat.Prime 11916494127005110953362331643077498901086475214793091213 := ecPrime11916494127005110953362331643077498901086475214793091213

end TailCertificate.DNew.P0899F2

public theorem TailCertificate.DNew.prime_11916494127005110953362331643077498901086475214793091213 : Nat.Prime 11916494127005110953362331643077498901086475214793091213 := TailCertificate.DNew.P0899F2.primeLeaf

#print axioms TailCertificate.DNew.prime_11916494127005110953362331643077498901086475214793091213

