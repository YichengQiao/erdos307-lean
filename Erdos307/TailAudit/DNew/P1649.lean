module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1649F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime80407 : Nat.Prime 80407 := by norm_num

private theorem ecPrime19604539649213573639093 : Nat.Prime 19604539649213573639093 := by
  refine blsCheck 19604539649213573639093 7723359745454736758631 66632637644 27687723567 4 27687723566 36 [2, 2, 31, 41, 163, 80407] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime41 | exact ecPrime163 | exact ecPrime80407

private theorem ecPrime21336796772618085005843257481 : Nat.Prime 21336796772618085005843257481 := by
  refine fastPratt 21336796772618085005843257481 3 95 [2, 2, 2, 5, 7, 13, 13, 23, 19604539649213573639093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime13 | exact ecPrime23 | exact ecPrime19604539649213573639093

private theorem ecPrime782206969684178996314213819253461 : Nat.Prime 782206969684178996314213819253461 := by
  refine fastPratt 782206969684178996314213819253461 10 110 [2, 2, 3, 5, 13, 47, 21336796772618085005843257481] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime47 | exact ecPrime21336796772618085005843257481

public theorem primeLeaf : Nat.Prime 782206969684178996314213819253461 := ecPrime782206969684178996314213819253461

end TailCertificate.DNew.P1649F0

public theorem TailCertificate.DNew.prime_782206969684178996314213819253461 : Nat.Prime 782206969684178996314213819253461 := TailCertificate.DNew.P1649F0.primeLeaf

#print axioms TailCertificate.DNew.prime_782206969684178996314213819253461


namespace TailCertificate.DNew.P1649F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime421 : Nat.Prime 421 := by norm_num

private theorem ecPrime85703 : Nat.Prime 85703 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime2311 : Nat.Prime 2311 := by norm_num

private theorem ecPrime1487 : Nat.Prime 1487 := by norm_num

private theorem ecPrime2969 : Nat.Prime 2969 := by norm_num

private theorem ecPrime17659613 : Nat.Prime 17659613 := by
  refine fastPratt 17659613 2 25 [2, 2, 1487, 2969] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1487 | exact ecPrime2969

private theorem ecPrime35319227 : Nat.Prime 35319227 := by
  refine fastPratt 35319227 2 26 [2, 17659613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17659613

private theorem ecPrime1554045989 : Nat.Prime 1554045989 := by
  refine fastPratt 1554045989 2 31 [2, 2, 11, 35319227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime35319227

private theorem ecPrime2054280960491189 : Nat.Prime 2054280960491189 := by
  refine fastPratt 2054280960491189 2 51 [2, 2, 11, 13, 2311, 1554045989] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime2311 | exact ecPrime1554045989

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime4447 : Nat.Prime 4447 := by norm_num

private theorem ecPrime955103 : Nat.Prime 955103 := by norm_num

private theorem ecPrime2174639636993 : Nat.Prime 2174639636993 := by
  refine fastPratt 2174639636993 3 41 [2, 2, 2, 2, 2, 2, 2, 2, 2, 4447, 955103] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4447 | exact ecPrime955103

private theorem ecPrime13047837821959 : Nat.Prime 13047837821959 := by
  refine fastPratt 13047837821959 6 44 [2, 3, 2174639636993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2174639636993

private theorem ecPrime1025873200913704417 : Nat.Prime 1025873200913704417 := by
  refine fastPratt 1025873200913704417 10 60 [2, 2, 2, 2, 2, 3, 3, 3, 7, 13, 13047837821959] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime13047837821959

private theorem ecPrime8495485506533283502387769326979847706972047979848120652950952865095684602473 : Nat.Prime 8495485506533283502387769326979847706972047979848120652950952865095684602473 := by
  refine partialOrder 8495485506533283502387769326979847706972047979848120652950952865095684602473 3907226571959810005129241291370549152021284274519799822180618372706397082846 608305345936928080005029939133321409807352 139 [2, 2, 2, 421, 85703, 2054280960491189, 1025873200913704417] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime421 | exact ecPrime85703 | exact ecPrime2054280960491189 | exact ecPrime1025873200913704417

public theorem primeLeaf : Nat.Prime 8495485506533283502387769326979847706972047979848120652950952865095684602473 := ecPrime8495485506533283502387769326979847706972047979848120652950952865095684602473

end TailCertificate.DNew.P1649F1

public theorem TailCertificate.DNew.prime_8495485506533283502387769326979847706972047979848120652950952865095684602473 : Nat.Prime 8495485506533283502387769326979847706972047979848120652950952865095684602473 := TailCertificate.DNew.P1649F1.primeLeaf

#print axioms TailCertificate.DNew.prime_8495485506533283502387769326979847706972047979848120652950952865095684602473

