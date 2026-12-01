module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0523F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1279 : Nat.Prime 1279 := by norm_num

private theorem ecPrime2797 : Nat.Prime 2797 := by norm_num

private theorem ecPrime107320891 : Nat.Prime 107320891 := by
  refine fastPratt 107320891 2 27 [2, 3, 5, 1279, 2797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1279 | exact ecPrime2797

private theorem ecPrime40352655017 : Nat.Prime 40352655017 := by
  refine fastPratt 40352655017 3 36 [2, 2, 2, 47, 107320891] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime107320891

public theorem primeLeaf : Nat.Prime 40352655017 := ecPrime40352655017

end TailCertificate.DNew.P0523F0

public theorem TailCertificate.DNew.prime_40352655017 : Nat.Prime 40352655017 := TailCertificate.DNew.P0523F0.primeLeaf

#print axioms TailCertificate.DNew.prime_40352655017


namespace TailCertificate.DNew.P0523F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime2441 : Nat.Prime 2441 := by norm_num

private theorem ecPrime4507 : Nat.Prime 4507 := by norm_num

private theorem ecPrime9001 : Nat.Prime 9001 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime143053 : Nat.Prime 143053 := by norm_num

private theorem ecPrime78679151 : Nat.Prime 78679151 := by
  refine fastPratt 78679151 11 27 [2, 5, 5, 11, 143053] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime143053

private theorem ecPrime2360374531 : Nat.Prime 2360374531 := by
  refine fastPratt 2360374531 7 32 [2, 3, 5, 78679151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime78679151

private theorem ecPrime569850220061274871713287 : Nat.Prime 569850220061274871713287 := by
  refine fastPratt 569850220061274871713287 5 79 [2, 23, 53, 2441, 4507, 9001, 2360374531] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime53 | exact ecPrime2441 | exact ecPrime4507 | exact ecPrime9001 | exact ecPrime2360374531

private theorem ecPrime3836513187461212706160474447779 : Nat.Prime 3836513187461212706160474447779 := by
  refine fastPratt 3836513187461212706160474447779 2 102 [2, 89, 109, 347, 569850220061274871713287] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime89 | exact ecPrime109 | exact ecPrime347 | exact ecPrime569850220061274871713287

public theorem primeLeaf : Nat.Prime 3836513187461212706160474447779 := ecPrime3836513187461212706160474447779

end TailCertificate.DNew.P0523F1

public theorem TailCertificate.DNew.prime_3836513187461212706160474447779 : Nat.Prime 3836513187461212706160474447779 := TailCertificate.DNew.P0523F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3836513187461212706160474447779


namespace TailCertificate.DNew.P0523F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime397 : Nat.Prime 397 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime1001423767 : Nat.Prime 1001423767 := by
  refine fastPratt 1001423767 6 30 [2, 3, 7, 19, 29, 109, 397] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime29 | exact ecPrime109 | exact ecPrime397

private theorem ecPrime4005695069 : Nat.Prime 4005695069 := by
  refine fastPratt 4005695069 2 32 [2, 2, 1001423767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1001423767

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime821 : Nat.Prime 821 := by norm_num

private theorem ecPrime789972769 : Nat.Prime 789972769 := by
  refine fastPratt 789972769 7 30 [2, 2, 2, 2, 2, 3, 3, 13, 257, 821] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime257 | exact ecPrime821

private theorem ecPrime7899727691 : Nat.Prime 7899727691 := by
  refine fastPratt 7899727691 2 33 [2, 5, 789972769] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime789972769

private theorem ecPrime63197821529 : Nat.Prime 63197821529 := by
  refine fastPratt 63197821529 3 36 [2, 2, 2, 7899727691] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7899727691

private theorem ecPrime92900797647631 : Nat.Prime 92900797647631 := by
  refine fastPratt 92900797647631 3 47 [2, 3, 5, 7, 7, 63197821529] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime63197821529

private theorem ecPrime3107821437971551609944162115216516501788879498664191762815495870721171491 : Nat.Prime 3107821437971551609944162115216516501788879498664191762815495870721171491 := by
  refine blsCheck 3107821437971551609944162115216516501788879498664191762815495870721171491 1780583963677123487886196766529555757673791368393845903771250418635429723 1477365100161830716039209830 1308448164158269553899231593 1423902941687034907 1308448164158269553899231592 91 [2, 5, 397, 4005695069, 92900797647631] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime397 | exact ecPrime4005695069 | exact ecPrime92900797647631

public theorem primeLeaf : Nat.Prime 3107821437971551609944162115216516501788879498664191762815495870721171491 := ecPrime3107821437971551609944162115216516501788879498664191762815495870721171491

end TailCertificate.DNew.P0523F2

public theorem TailCertificate.DNew.prime_3107821437971551609944162115216516501788879498664191762815495870721171491 : Nat.Prime 3107821437971551609944162115216516501788879498664191762815495870721171491 := TailCertificate.DNew.P0523F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3107821437971551609944162115216516501788879498664191762815495870721171491

