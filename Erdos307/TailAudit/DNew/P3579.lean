module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3579F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime51263 : Nat.Prime 51263 := by norm_num

public theorem primeLeaf : Nat.Prime 51263 := ecPrime51263

end TailCertificate.DNew.P3579F0

public theorem TailCertificate.DNew.prime_51263 : Nat.Prime 51263 := TailCertificate.DNew.P3579F0.primeLeaf

#print axioms TailCertificate.DNew.prime_51263


namespace TailCertificate.DNew.P3579F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime701 : Nat.Prime 701 := by norm_num

private theorem ecPrime34519 : Nat.Prime 34519 := by norm_num

private theorem ecPrime48395639 : Nat.Prime 48395639 := by
  refine fastPratt 48395639 13 26 [2, 701, 34519] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime701 | exact ecPrime34519

private theorem ecPrime599 : Nat.Prime 599 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime4630271 : Nat.Prime 4630271 := by
  refine fastPratt 4630271 14 23 [2, 5, 599, 773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime599 | exact ecPrime773

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime86311 : Nat.Prime 86311 := by norm_num

private theorem ecPrime42465013 : Nat.Prime 42465013 := by
  refine fastPratt 42465013 2 26 [2, 2, 3, 41, 86311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime86311

private theorem ecPrime393249036417047 : Nat.Prime 393249036417047 := by
  refine fastPratt 393249036417047 5 49 [2, 4630271, 42465013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4630271 | exact ecPrime42465013

private theorem ecPrime7267654405875047167307296299853082457630960214530041 : Nat.Prime 7267654405875047167307296299853082457630960214530041 := by
  refine blsCheck 7267654405875047167307296299853082457630960214530041 5528018019238926179197356988394502409662573486365568 8373876897556394425534520 5386696508406215822215617 103 5386696508406215822215616 83 [2, 2, 2, 5, 11, 48395639, 393249036417047] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime48395639 | exact ecPrime393249036417047

public theorem primeLeaf : Nat.Prime 7267654405875047167307296299853082457630960214530041 := ecPrime7267654405875047167307296299853082457630960214530041

end TailCertificate.DNew.P3579F1

public theorem TailCertificate.DNew.prime_7267654405875047167307296299853082457630960214530041 : Nat.Prime 7267654405875047167307296299853082457630960214530041 := TailCertificate.DNew.P3579F1.primeLeaf

#print axioms TailCertificate.DNew.prime_7267654405875047167307296299853082457630960214530041


namespace TailCertificate.DNew.P3579F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime2197651 : Nat.Prime 2197651 := by
  refine fastPratt 2197651 2 22 [2, 3, 5, 5, 7, 7, 13, 23] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime13 | exact ecPrime23

private theorem ecPrime4673 : Nat.Prime 4673 := by norm_num

private theorem ecPrime22567 : Nat.Prime 22567 := by norm_num

private theorem ecPrime632733547 : Nat.Prime 632733547 := by
  refine fastPratt 632733547 2 30 [2, 3, 4673, 22567] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4673 | exact ecPrime22567

private theorem ecPrime1648716881957468238727730752384871728074415335615392389691 : Nat.Prime 1648716881957468238727730752384871728074415335615392389691 := by
  refine blsCheck 1648716881957468238727730752384871728074415335615392389691 58463745285907612617861983732579877276429802802594773883 17423309729095155410 13353474861380053269 5431062127762268224 13353474861380053268 64 [2, 5, 7, 179, 2197651, 632733547] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime179 | exact ecPrime2197651 | exact ecPrime632733547

public theorem primeLeaf : Nat.Prime 1648716881957468238727730752384871728074415335615392389691 := ecPrime1648716881957468238727730752384871728074415335615392389691

end TailCertificate.DNew.P3579F2

public theorem TailCertificate.DNew.prime_1648716881957468238727730752384871728074415335615392389691 : Nat.Prime 1648716881957468238727730752384871728074415335615392389691 := TailCertificate.DNew.P3579F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1648716881957468238727730752384871728074415335615392389691

