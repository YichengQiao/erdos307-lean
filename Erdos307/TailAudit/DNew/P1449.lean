module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1449F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime2713 : Nat.Prime 2713 := by norm_num

private theorem ecPrime54917 : Nat.Prime 54917 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime659 : Nat.Prime 659 := by norm_num

private theorem ecPrime1217833 : Nat.Prime 1217833 := by
  refine fastPratt 1217833 35 21 [2, 2, 2, 3, 7, 11, 659] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime659

private theorem ecPrime431 : Nat.Prime 431 := by norm_num

private theorem ecPrime1583 : Nat.Prime 1583 := by norm_num

private theorem ecPrime3229 : Nat.Prime 3229 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime587131 : Nat.Prime 587131 := by norm_num

private theorem ecPrime18681043009696016023 : Nat.Prime 18681043009696016023 := by
  refine partialOrder 18681043009696016023 10297098415482273992 736477163946 40 [2, 3, 3, 3, 3, 3, 29, 89, 587131] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime89 | exact ecPrime587131

private theorem ecPrime190976564222724507547353323 : Nat.Prime 190976564222724507547353323 := by
  refine fastPratt 190976564222724507547353323 2 88 [2, 1583, 3229, 18681043009696016023] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1583 | exact ecPrime3229 | exact ecPrime18681043009696016023

private theorem ecPrime1316974386879908204046548515409 : Nat.Prime 1316974386879908204046548515409 := by
  refine fastPratt 1316974386879908204046548515409 3 101 [2, 2, 2, 2, 431, 190976564222724507547353323] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime431 | exact ecPrime190976564222724507547353323

private theorem ecPrime1433748298604186014524662847063171619416919423 : Nat.Prime 1433748298604186014524662847063171619416919423 := by
  refine fastPratt 1433748298604186014524662847063171619416919423 3 151 [2, 3, 2713, 54917, 1217833, 1316974386879908204046548515409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2713 | exact ecPrime54917 | exact ecPrime1217833 | exact ecPrime1316974386879908204046548515409

public theorem primeLeaf : Nat.Prime 1433748298604186014524662847063171619416919423 := ecPrime1433748298604186014524662847063171619416919423

end TailCertificate.DNew.P1449F0

public theorem TailCertificate.DNew.prime_1433748298604186014524662847063171619416919423 : Nat.Prime 1433748298604186014524662847063171619416919423 := TailCertificate.DNew.P1449F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1433748298604186014524662847063171619416919423


namespace TailCertificate.DNew.P1449F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime3229 : Nat.Prime 3229 := by norm_num

private theorem ecPrime3559 : Nat.Prime 3559 := by norm_num

private theorem ecPrime6967 : Nat.Prime 6967 := by norm_num

private theorem ecPrime13721 : Nat.Prime 13721 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime141767 : Nat.Prime 141767 := by norm_num

private theorem ecPrime1567943021 : Nat.Prime 1567943021 := by
  refine fastPratt 1567943021 2 31 [2, 2, 5, 7, 79, 141767] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime79 | exact ecPrime141767

private theorem ecPrime1445998567493121925670513461084090517051066416258958438757443 : Nat.Prime 1445998567493121925670513461084090517051066416258958438757443 := by
  refine blsCheck 1445998567493121925670513461084090517051066416258958438757443 480473863858718449245741242491203092526035463934987960558503 7582421494634304727078388434 6159915734444284003486691613 25150 6159915734444284003486691612 93 [2, 31, 71, 3229, 3559, 6967, 13721, 1567943021] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime71 | exact ecPrime3229 | exact ecPrime3559 | exact ecPrime6967 | exact ecPrime13721 | exact ecPrime1567943021

private theorem ecPrime5292354757024826247954079267567771292406903083507787885852241381 : Nat.Prime 5292354757024826247954079267567771292406903083507787885852241381 := by
  refine fastPratt 5292354757024826247954079267567771292406903083507787885852241381 6 212 [2, 2, 3, 5, 61, 1445998567493121925670513461084090517051066416258958438757443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime61 | exact ecPrime1445998567493121925670513461084090517051066416258958438757443

public theorem primeLeaf : Nat.Prime 5292354757024826247954079267567771292406903083507787885852241381 := ecPrime5292354757024826247954079267567771292406903083507787885852241381

end TailCertificate.DNew.P1449F1

public theorem TailCertificate.DNew.prime_5292354757024826247954079267567771292406903083507787885852241381 : Nat.Prime 5292354757024826247954079267567771292406903083507787885852241381 := TailCertificate.DNew.P1449F1.primeLeaf

#print axioms TailCertificate.DNew.prime_5292354757024826247954079267567771292406903083507787885852241381

