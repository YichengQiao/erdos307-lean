module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2324F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime11527 : Nat.Prime 11527 := by norm_num

private theorem ecPrime17327 : Nat.Prime 17327 := by norm_num

private theorem ecPrime4729 : Nat.Prime 4729 := by norm_num

private theorem ecPrime779069 : Nat.Prime 779069 := by norm_num

private theorem ecPrime7368434603 : Nat.Prime 7368434603 := by
  refine fastPratt 7368434603 2 33 [2, 4729, 779069] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4729 | exact ecPrime779069

private theorem ecPrime12962602630350945552697 : Nat.Prime 12962602630350945552697 := by
  refine fastPratt 12962602630350945552697 7 74 [2, 2, 2, 3, 367, 11527, 17327, 7368434603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime367 | exact ecPrime11527 | exact ecPrime17327 | exact ecPrime7368434603

public theorem primeLeaf : Nat.Prime 12962602630350945552697 := ecPrime12962602630350945552697

end TailCertificate.DNew.P2324F0

public theorem TailCertificate.DNew.prime_12962602630350945552697 : Nat.Prime 12962602630350945552697 := TailCertificate.DNew.P2324F0.primeLeaf

#print axioms TailCertificate.DNew.prime_12962602630350945552697


namespace TailCertificate.DNew.P2324F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime154229 : Nat.Prime 154229 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime57283 : Nat.Prime 57283 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime43223 : Nat.Prime 43223 := by norm_num

private theorem ecPrime6569897 : Nat.Prime 6569897 := by
  refine fastPratt 6569897 3 23 [2, 2, 2, 19, 43223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime43223

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime8837 : Nat.Prime 8837 := by norm_num

private theorem ecPrime2093308561 : Nat.Prime 2093308561 := by
  refine fastPratt 2093308561 13 31 [2, 2, 2, 2, 3, 3, 5, 7, 47, 8837] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime47 | exact ecPrime8837

private theorem ecPrime1789648333866078379741254629140036395560080013730145277130100745532635261630104361 : Nat.Prime 1789648333866078379741254629140036395560080013730145277130100745532635261630104361 := by
  refine blsCheck 1789648333866078379741254629140036395560080013730145277130100745532635261630104361 564556164312136214290763792455785042873230356828411068046356818858966768358350198 9832126597096490322664420840 4453981673358539719122440049 18512828451632786082594247 4453981673358539719122440048 93 [2, 2, 2, 5, 7, 29, 29, 53, 57283, 6569897, 2093308561] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime29 | exact ecPrime53 | exact ecPrime57283 | exact ecPrime6569897 | exact ecPrime2093308561

private theorem ecPrime51396326416352477783520452300481902068691591762122121133845556914231634083649899449658909153 : Nat.Prime 51396326416352477783520452300481902068691591762122121133845556914231634083649899449658909153 := by
  refine fastPratt 51396326416352477783520452300481902068691591762122121133845556914231634083649899449658909153 3 305 [2, 2, 2, 2, 2, 11, 23, 23, 154229, 1789648333866078379741254629140036395560080013730145277130100745532635261630104361] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime23 | exact ecPrime154229 | exact ecPrime1789648333866078379741254629140036395560080013730145277130100745532635261630104361

public theorem primeLeaf : Nat.Prime 51396326416352477783520452300481902068691591762122121133845556914231634083649899449658909153 := ecPrime51396326416352477783520452300481902068691591762122121133845556914231634083649899449658909153

end TailCertificate.DNew.P2324F1

public theorem TailCertificate.DNew.prime_51396326416352477783520452300481902068691591762122121133845556914231634083649899449658909153 : Nat.Prime 51396326416352477783520452300481902068691591762122121133845556914231634083649899449658909153 := TailCertificate.DNew.P2324F1.primeLeaf

#print axioms TailCertificate.DNew.prime_51396326416352477783520452300481902068691591762122121133845556914231634083649899449658909153

