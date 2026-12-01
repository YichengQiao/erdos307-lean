module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1824F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime6389 : Nat.Prime 6389 := by norm_num

public theorem primeLeaf : Nat.Prime 6389 := ecPrime6389

end TailCertificate.DNew.P1824F0

public theorem TailCertificate.DNew.prime_6389 : Nat.Prime 6389 := TailCertificate.DNew.P1824F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6389


namespace TailCertificate.DNew.P1824F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime2339 : Nat.Prime 2339 := by norm_num

private theorem ecPrime3037 : Nat.Prime 3037 := by norm_num

private theorem ecPrime227313377 : Nat.Prime 227313377 := by
  refine fastPratt 227313377 3 28 [2, 2, 2, 2, 2, 2339, 3037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2339 | exact ecPrime3037

public theorem primeLeaf : Nat.Prime 227313377 := ecPrime227313377

end TailCertificate.DNew.P1824F1

public theorem TailCertificate.DNew.prime_227313377 : Nat.Prime 227313377 := TailCertificate.DNew.P1824F1.primeLeaf

#print axioms TailCertificate.DNew.prime_227313377


namespace TailCertificate.DNew.P1824F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime577 : Nat.Prime 577 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime2011 : Nat.Prime 2011 := by norm_num

private theorem ecPrime55921 : Nat.Prime 55921 := by norm_num

private theorem ecPrime193326824679639205611468330037334737807 : Nat.Prime 193326824679639205611468330037334737807 := by
  refine blsCheck 193326824679639205611468330037334737807 43903490901968382326352406904200751305 11525260610639634 7011070453660441 1455427 7011070453660440 54 [2, 3, 31, 41, 89, 151, 2011, 55921] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime41 | exact ecPrime89 | exact ecPrime151 | exact ecPrime2011 | exact ecPrime55921

private theorem ecPrime5137973555317392904637861449436831139496272341 : Nat.Prime 5137973555317392904637861449436831139496272341 := by
  refine fastPratt 5137973555317392904637861449436831139496272341 2 152 [2, 2, 5, 7, 7, 47, 577, 193326824679639205611468330037334737807] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime47 | exact ecPrime577 | exact ecPrime193326824679639205611468330037334737807

public theorem primeLeaf : Nat.Prime 5137973555317392904637861449436831139496272341 := ecPrime5137973555317392904637861449436831139496272341

end TailCertificate.DNew.P1824F2

public theorem TailCertificate.DNew.prime_5137973555317392904637861449436831139496272341 : Nat.Prime 5137973555317392904637861449436831139496272341 := TailCertificate.DNew.P1824F2.primeLeaf

#print axioms TailCertificate.DNew.prime_5137973555317392904637861449436831139496272341


namespace TailCertificate.DNew.P1824F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime190027 : Nat.Prime 190027 := by norm_num

private theorem ecPrime56485525751 : Nat.Prime 56485525751 := by
  refine fastPratt 56485525751 7 36 [2, 5, 5, 5, 29, 41, 190027] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29 | exact ecPrime41 | exact ecPrime190027

private theorem ecPrime37393418047163 : Nat.Prime 37393418047163 := by
  refine fastPratt 37393418047163 2 46 [2, 331, 56485525751] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime331 | exact ecPrime56485525751

private theorem ecPrime1586208779666055988837357318013733870120291292092829 : Nat.Prime 1586208779666055988837357318013733870120291292092829 := by
  refine blsCheck 1586208779666055988837357318013733870120291292092829 229937081202890531715148688338315336442147066187360 2656877139087025476 532061001836047331 224707415892997 532061001836047330 62 [2, 2, 3, 31, 191, 37393418047163] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime191 | exact ecPrime37393418047163

public theorem primeLeaf : Nat.Prime 1586208779666055988837357318013733870120291292092829 := ecPrime1586208779666055988837357318013733870120291292092829

end TailCertificate.DNew.P1824F3

public theorem TailCertificate.DNew.prime_1586208779666055988837357318013733870120291292092829 : Nat.Prime 1586208779666055988837357318013733870120291292092829 := TailCertificate.DNew.P1824F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1586208779666055988837357318013733870120291292092829

