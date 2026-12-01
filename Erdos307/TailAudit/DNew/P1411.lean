module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1411F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime1447 : Nat.Prime 1447 := by norm_num

private theorem ecPrime478321 : Nat.Prime 478321 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime3221 : Nat.Prime 3221 := by norm_num

private theorem ecPrime344395763 : Nat.Prime 344395763 := by
  refine fastPratt 344395763 2 29 [2, 193, 277, 3221] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime193 | exact ecPrime277 | exact ecPrime3221

private theorem ecPrime237541588857177527857037 : Nat.Prime 237541588857177527857037 := by
  refine partialOrder 237541588857177527857037 140476947305421342742577 658926903015692 50 [2, 2, 478321, 344395763] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime478321 | exact ecPrime344395763

private theorem ecPrime3178747336097954244218857720673 : Nat.Prime 3178747336097954244218857720673 := by
  refine fastPratt 3178747336097954244218857720673 3 102 [2, 2, 2, 2, 2, 17, 17, 1447, 237541588857177527857037] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime1447 | exact ecPrime237541588857177527857037

public theorem primeLeaf : Nat.Prime 3178747336097954244218857720673 := ecPrime3178747336097954244218857720673

end TailCertificate.DNew.P1411F0

public theorem TailCertificate.DNew.prime_3178747336097954244218857720673 : Nat.Prime 3178747336097954244218857720673 := TailCertificate.DNew.P1411F0.primeLeaf

#print axioms TailCertificate.DNew.prime_3178747336097954244218857720673


namespace TailCertificate.DNew.P1411F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime2347 : Nat.Prime 2347 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime445657 : Nat.Prime 445657 := by norm_num

private theorem ecPrime31195991 : Nat.Prime 31195991 := by
  refine fastPratt 31195991 7 25 [2, 5, 7, 445657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime445657

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime977 : Nat.Prime 977 := by norm_num

private theorem ecPrime3313 : Nat.Prime 3313 := by norm_num

private theorem ecPrime860989067 : Nat.Prime 860989067 := by
  refine fastPratt 860989067 2 30 [2, 7, 19, 977, 3313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime19 | exact ecPrime977 | exact ecPrime3313

private theorem ecPrime1511 : Nat.Prime 1511 := by norm_num

private theorem ecPrime3674753 : Nat.Prime 3674753 := by
  refine fastPratt 3674753 3 22 [2, 2, 2, 2, 2, 2, 2, 19, 1511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime1511

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime1596869 : Nat.Prime 1596869 := by
  refine fastPratt 1596869 2 21 [2, 2, 7, 13, 41, 107] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime41 | exact ecPrime107

private theorem ecPrime2369753597 : Nat.Prime 2369753597 := by
  refine fastPratt 2369753597 3 32 [2, 2, 7, 53, 1596869] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime53 | exact ecPrime1596869

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime701 : Nat.Prime 701 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime4297 : Nat.Prime 4297 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime430057 : Nat.Prime 430057 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime3329 : Nat.Prime 3329 := by norm_num

private theorem ecPrime68251159 : Nat.Prime 68251159 := by
  refine fastPratt 68251159 3 27 [2, 3, 3, 17, 67, 3329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime67 | exact ecPrime3329

private theorem ecPrime6464636075550631499 : Nat.Prime 6464636075550631499 := by
  refine fastPratt 6464636075550631499 2 63 [2, 13, 43, 197, 430057, 68251159] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime43 | exact ecPrime197 | exact ecPrime430057 | exact ecPrime68251159

private theorem ecPrime39889985187096567259527509 : Nat.Prime 39889985187096567259527509 := by
  refine fastPratt 39889985187096567259527509 2 86 [2, 2, 359, 4297, 6464636075550631499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime359 | exact ecPrime4297 | exact ecPrime6464636075550631499

private theorem ecPrime1405374062961287640036306216791655041 : Nat.Prime 1405374062961287640036306216791655041 := by
  refine fastPratt 1405374062961287640036306216791655041 3 121 [2, 2, 2, 2, 2, 2, 2, 5, 11, 11, 11, 59, 701, 39889985187096567259527509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime59 | exact ecPrime701 | exact ecPrime39889985187096567259527509

private theorem ecPrime2375021174786693596003349283956727381565247894917873 : Nat.Prime 2375021174786693596003349283956727381565247894917873 := by
  refine fastPratt 2375021174786693596003349283956727381565247894917873 11 171 [2, 2, 2, 2, 3, 83, 179, 2369753597, 1405374062961287640036306216791655041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime83 | exact ecPrime179 | exact ecPrime2369753597 | exact ecPrime1405374062961287640036306216791655041

private theorem ecPrime17455232374221853303988191582535671631178078795186277120739 : Nat.Prime 17455232374221853303988191582535671631178078795186277120739 := by
  refine fastPratt 17455232374221853303988191582535671631178078795186277120739 2 194 [2, 3674753, 2375021174786693596003349283956727381565247894917873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3674753 | exact ecPrime2375021174786693596003349283956727381565247894917873

private theorem ecPrime160652690519727966433791062722703194123321380703565679960936531210500921217025547 : Nat.Prime 160652690519727966433791062722703194123321380703565679960936531210500921217025547 := by
  refine fastPratt 160652690519727966433791062722703194123321380703565679960936531210500921217025547 2 267 [2, 73, 2347, 31195991, 860989067, 17455232374221853303988191582535671631178078795186277120739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime73 | exact ecPrime2347 | exact ecPrime31195991 | exact ecPrime860989067 | exact ecPrime17455232374221853303988191582535671631178078795186277120739

public theorem primeLeaf : Nat.Prime 160652690519727966433791062722703194123321380703565679960936531210500921217025547 := ecPrime160652690519727966433791062722703194123321380703565679960936531210500921217025547

end TailCertificate.DNew.P1411F1

public theorem TailCertificate.DNew.prime_160652690519727966433791062722703194123321380703565679960936531210500921217025547 : Nat.Prime 160652690519727966433791062722703194123321380703565679960936531210500921217025547 := TailCertificate.DNew.P1411F1.primeLeaf

#print axioms TailCertificate.DNew.prime_160652690519727966433791062722703194123321380703565679960936531210500921217025547

