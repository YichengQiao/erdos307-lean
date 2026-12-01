module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1389F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime463 : Nat.Prime 463 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime18320326621 : Nat.Prime 18320326621 := by
  refine fastPratt 18320326621 2 35 [2, 2, 3, 5, 23, 53, 463, 541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime53 | exact ecPrime463 | exact ecPrime541

public theorem primeLeaf : Nat.Prime 18320326621 := ecPrime18320326621

end TailCertificate.DNew.P1389F0

public theorem TailCertificate.DNew.prime_18320326621 : Nat.Prime 18320326621 := TailCertificate.DNew.P1389F0.primeLeaf

#print axioms TailCertificate.DNew.prime_18320326621


namespace TailCertificate.DNew.P1389F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime9419 : Nat.Prime 9419 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime8419 : Nat.Prime 8419 := by norm_num

private theorem ecPrime13691 : Nat.Prime 13691 := by norm_num

private theorem ecPrime34809887759 : Nat.Prime 34809887759 := by
  refine fastPratt 34809887759 11 36 [2, 151, 8419, 13691] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime151 | exact ecPrime8419 | exact ecPrime13691

private theorem ecPrime255086230919972339 : Nat.Prime 255086230919972339 := by
  refine fastPratt 255086230919972339 2 58 [2, 389, 9419, 34809887759] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime389 | exact ecPrime9419 | exact ecPrime34809887759

public theorem primeLeaf : Nat.Prime 255086230919972339 := ecPrime255086230919972339

end TailCertificate.DNew.P1389F1

public theorem TailCertificate.DNew.prime_255086230919972339 : Nat.Prime 255086230919972339 := TailCertificate.DNew.P1389F1.primeLeaf

#print axioms TailCertificate.DNew.prime_255086230919972339


namespace TailCertificate.DNew.P1389F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime3019 : Nat.Prime 3019 := by norm_num

private theorem ecPrime49921 : Nat.Prime 49921 := by norm_num

private theorem ecPrime520813 : Nat.Prime 520813 := by norm_num

private theorem ecPrime935982207829 : Nat.Prime 935982207829 := by
  refine fastPratt 935982207829 6 40 [2, 2, 3, 3, 49921, 520813] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime49921 | exact ecPrime520813

private theorem ecPrime3470058015737488517983592789728729764847 : Nat.Prime 3470058015737488517983592789728729764847 := by
  refine blsCheck 3470058015737488517983592789728729764847 2245651156819928154545453336343868169716 2763564219156164478 987720826195100245 454 987720826195100244 62 [2, 3, 163, 3019, 935982207829] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime163 | exact ecPrime3019 | exact ecPrime935982207829

public theorem primeLeaf : Nat.Prime 3470058015737488517983592789728729764847 := ecPrime3470058015737488517983592789728729764847

end TailCertificate.DNew.P1389F2

public theorem TailCertificate.DNew.prime_3470058015737488517983592789728729764847 : Nat.Prime 3470058015737488517983592789728729764847 := TailCertificate.DNew.P1389F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3470058015737488517983592789728729764847


namespace TailCertificate.DNew.P1389F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime4253 : Nat.Prime 4253 := by norm_num

private theorem ecPrime18229 : Nat.Prime 18229 := by norm_num

private theorem ecPrime140407 : Nat.Prime 140407 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1307 : Nat.Prime 1307 := by norm_num

private theorem ecPrime15329 : Nat.Prime 15329 := by norm_num

private theorem ecPrime80140013 : Nat.Prime 80140013 := by
  refine fastPratt 80140013 2 27 [2, 2, 1307, 15329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1307 | exact ecPrime15329

private theorem ecPrime480840079 : Nat.Prime 480840079 := by
  refine fastPratt 480840079 19 29 [2, 3, 80140013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime80140013

private theorem ecPrime4808400791 : Nat.Prime 4808400791 := by
  refine fastPratt 4808400791 17 33 [2, 5, 480840079] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime480840079

private theorem ecPrime1961827522729 : Nat.Prime 1961827522729 := by
  refine fastPratt 1961827522729 11 41 [2, 2, 2, 3, 17, 4808400791] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime4808400791

private theorem ecPrime270425470696411009799494316618340254018663 : Nat.Prime 270425470696411009799494316618340254018663 := by
  refine partialOrder 270425470696411009799494316618340254018663 101639708481047932287255991106312905143042 42710809866997812404219422 86 [2, 4253, 18229, 140407, 1961827522729] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4253 | exact ecPrime18229 | exact ecPrime140407 | exact ecPrime1961827522729

public theorem primeLeaf : Nat.Prime 270425470696411009799494316618340254018663 := ecPrime270425470696411009799494316618340254018663

end TailCertificate.DNew.P1389F3

public theorem TailCertificate.DNew.prime_270425470696411009799494316618340254018663 : Nat.Prime 270425470696411009799494316618340254018663 := TailCertificate.DNew.P1389F3.primeLeaf

#print axioms TailCertificate.DNew.prime_270425470696411009799494316618340254018663

