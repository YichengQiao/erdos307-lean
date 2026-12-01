module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2602F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime9739 : Nat.Prime 9739 := by norm_num

private theorem ecPrime4947413 : Nat.Prime 4947413 := by
  refine fastPratt 4947413 2 23 [2, 2, 127, 9739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime127 | exact ecPrime9739

public theorem primeLeaf : Nat.Prime 4947413 := ecPrime4947413

end TailCertificate.DNew.P2602F0

public theorem TailCertificate.DNew.prime_4947413 : Nat.Prime 4947413 := TailCertificate.DNew.P2602F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4947413


namespace TailCertificate.DNew.P2602F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime509053 : Nat.Prime 509053 := by norm_num

private theorem ecPrime30543181 : Nat.Prime 30543181 := by
  refine fastPratt 30543181 2 25 [2, 2, 3, 5, 509053] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime509053

private theorem ecPrime5436686219 : Nat.Prime 5436686219 := by
  refine fastPratt 5436686219 2 33 [2, 89, 30543181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime89 | exact ecPrime30543181

public theorem primeLeaf : Nat.Prime 5436686219 := ecPrime5436686219

end TailCertificate.DNew.P2602F1

public theorem TailCertificate.DNew.prime_5436686219 : Nat.Prime 5436686219 := TailCertificate.DNew.P2602F1.primeLeaf

#print axioms TailCertificate.DNew.prime_5436686219


namespace TailCertificate.DNew.P2602F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime661 : Nat.Prime 661 := by norm_num

private theorem ecPrime10257333223 : Nat.Prime 10257333223 := by
  refine fastPratt 10257333223 5 34 [2, 3, 71, 73, 499, 661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime71 | exact ecPrime73 | exact ecPrime499 | exact ecPrime661

private theorem ecPrime86202628406093 : Nat.Prime 86202628406093 := by
  refine fastPratt 86202628406093 2 47 [2, 2, 11, 191, 10257333223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime191 | exact ecPrime10257333223

public theorem primeLeaf : Nat.Prime 86202628406093 := ecPrime86202628406093

end TailCertificate.DNew.P2602F2

public theorem TailCertificate.DNew.prime_86202628406093 : Nat.Prime 86202628406093 := TailCertificate.DNew.P2602F2.primeLeaf

#print axioms TailCertificate.DNew.prime_86202628406093


namespace TailCertificate.DNew.P2602F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime14983 : Nat.Prime 14983 := by norm_num

private theorem ecPrime147709 : Nat.Prime 147709 := by norm_num

private theorem ecPrime6203779 : Nat.Prime 6203779 := by
  refine fastPratt 6203779 3 23 [2, 3, 7, 147709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime147709

private theorem ecPrime929512207571 : Nat.Prime 929512207571 := by
  refine fastPratt 929512207571 6 40 [2, 5, 14983, 6203779] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime14983 | exact ecPrime6203779

private theorem ecPrime259919498603078731 : Nat.Prime 259919498603078731 := by
  refine fastPratt 259919498603078731 2 58 [2, 3, 3, 5, 13, 239, 929512207571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime239 | exact ecPrime929512207571

private theorem ecPrime9713789477643839258551301 : Nat.Prime 9713789477643839258551301 := by
  refine fastPratt 9713789477643839258551301 2 84 [2, 2, 5, 5, 7, 7, 29, 263, 259919498603078731] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime29 | exact ecPrime263 | exact ecPrime259919498603078731

public theorem primeLeaf : Nat.Prime 9713789477643839258551301 := ecPrime9713789477643839258551301

end TailCertificate.DNew.P2602F3

public theorem TailCertificate.DNew.prime_9713789477643839258551301 : Nat.Prime 9713789477643839258551301 := TailCertificate.DNew.P2602F3.primeLeaf

#print axioms TailCertificate.DNew.prime_9713789477643839258551301


namespace TailCertificate.DNew.P2602F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime177791 : Nat.Prime 177791 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime5147 : Nat.Prime 5147 := by norm_num

private theorem ecPrime34367 : Nat.Prime 34367 := by norm_num

private theorem ecPrime107021 : Nat.Prime 107021 := by norm_num

private theorem ecPrime107715217381206011 : Nat.Prime 107715217381206011 := by
  refine fastPratt 107715217381206011 2 57 [2, 5, 569, 5147, 34367, 107021] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime569 | exact ecPrime5147 | exact ecPrime34367 | exact ecPrime107021

private theorem ecPrime346980665925798485622801375588046457250231419533 : Nat.Prime 346980665925798485622801375588046457250231419533 := by
  refine partialOrder 346980665925798485622801375588046457250231419533 97329877116193907876173324659587663642736697643 5285619754904471420869476 83 [2, 2, 3, 23, 177791, 107715217381206011] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime177791 | exact ecPrime107715217381206011

private theorem ecPrime2435743900163234280135567289188733809813063024854661259 : Nat.Prime 2435743900163234280135567289188733809813063024854661259 := by
  refine fastPratt 2435743900163234280135567289188733809813063024854661259 10 181 [2, 3, 11, 31, 47, 73, 346980665925798485622801375588046457250231419533] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime31 | exact ecPrime47 | exact ecPrime73 | exact ecPrime346980665925798485622801375588046457250231419533

public theorem primeLeaf : Nat.Prime 2435743900163234280135567289188733809813063024854661259 := ecPrime2435743900163234280135567289188733809813063024854661259

end TailCertificate.DNew.P2602F4

public theorem TailCertificate.DNew.prime_2435743900163234280135567289188733809813063024854661259 : Nat.Prime 2435743900163234280135567289188733809813063024854661259 := TailCertificate.DNew.P2602F4.primeLeaf

#print axioms TailCertificate.DNew.prime_2435743900163234280135567289188733809813063024854661259

