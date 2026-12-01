module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1032F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime1229 : Nat.Prime 1229 := by norm_num

private theorem ecPrime15809959237 : Nat.Prime 15809959237 := by
  refine fastPratt 15809959237 5 34 [2, 2, 3, 23, 127, 367, 1229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime127 | exact ecPrime367 | exact ecPrime1229

private theorem ecPrime2124479082431113 : Nat.Prime 2124479082431113 := by
  refine fastPratt 2124479082431113 5 51 [2, 2, 2, 3, 11, 509, 15809959237] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime509 | exact ecPrime15809959237

public theorem primeLeaf : Nat.Prime 2124479082431113 := ecPrime2124479082431113

end TailCertificate.DNew.P1032F0

public theorem TailCertificate.DNew.prime_2124479082431113 : Nat.Prime 2124479082431113 := TailCertificate.DNew.P1032F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2124479082431113


namespace TailCertificate.DNew.P1032F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime199 : Nat.Prime 199 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime1063 : Nat.Prime 1063 := by norm_num

private theorem ecPrime108621593 : Nat.Prime 108621593 := by
  refine fastPratt 108621593 3 27 [2, 2, 2, 53, 241, 1063] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime241 | exact ecPrime1063

private theorem ecPrime15433607662999 : Nat.Prime 15433607662999 := by
  refine fastPratt 15433607662999 3 44 [2, 3, 7, 17, 199, 108621593] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime199 | exact ecPrime108621593

private theorem ecPrime61734430651997 : Nat.Prime 61734430651997 := by
  refine fastPratt 61734430651997 2 46 [2, 2, 15433607662999] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime15433607662999

private theorem ecPrime6420380787807689 : Nat.Prime 6420380787807689 := by
  refine fastPratt 6420380787807689 3 53 [2, 2, 2, 13, 61734430651997] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime61734430651997

public theorem primeLeaf : Nat.Prime 6420380787807689 := ecPrime6420380787807689

end TailCertificate.DNew.P1032F1

public theorem TailCertificate.DNew.prime_6420380787807689 : Nat.Prime 6420380787807689 := TailCertificate.DNew.P1032F1.primeLeaf

#print axioms TailCertificate.DNew.prime_6420380787807689


namespace TailCertificate.DNew.P1032F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime15773 : Nat.Prime 15773 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime79537 : Nat.Prime 79537 := by norm_num

private theorem ecPrime58698307 : Nat.Prime 58698307 := by
  refine fastPratt 58698307 3 26 [2, 3, 3, 41, 79537] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime79537

private theorem ecPrime1204202107522157 : Nat.Prime 1204202107522157 := by
  refine fastPratt 1204202107522157 2 51 [2, 2, 109, 211, 223, 58698307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime109 | exact ecPrime211 | exact ecPrime223 | exact ecPrime58698307

private theorem ecPrime21675637935398827 : Nat.Prime 21675637935398827 := by
  refine fastPratt 21675637935398827 2 55 [2, 3, 3, 1204202107522157] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1204202107522157

private theorem ecPrime6837796743100913965421 : Nat.Prime 6837796743100913965421 := by
  refine fastPratt 6837796743100913965421 2 73 [2, 2, 5, 15773, 21675637935398827] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime15773 | exact ecPrime21675637935398827

public theorem primeLeaf : Nat.Prime 6837796743100913965421 := ecPrime6837796743100913965421

end TailCertificate.DNew.P1032F2

public theorem TailCertificate.DNew.prime_6837796743100913965421 : Nat.Prime 6837796743100913965421 := TailCertificate.DNew.P1032F2.primeLeaf

#print axioms TailCertificate.DNew.prime_6837796743100913965421


namespace TailCertificate.DNew.P1032F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime13421 : Nat.Prime 13421 := by norm_num

private theorem ecPrime4670509 : Nat.Prime 4670509 := by
  refine fastPratt 4670509 2 23 [2, 2, 3, 29, 13421] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime13421

private theorem ecPrime27462592921 : Nat.Prime 27462592921 := by
  refine fastPratt 27462592921 17 35 [2, 2, 2, 3, 5, 7, 7, 4670509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime4670509

private theorem ecPrime150589 : Nat.Prime 150589 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime2672701 : Nat.Prime 2672701 := by
  refine fastPratt 2672701 6 22 [2, 2, 3, 5, 5, 59, 151] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime59 | exact ecPrime151

private theorem ecPrime601 : Nat.Prime 601 := by norm_num

private theorem ecPrime3637 : Nat.Prime 3637 := by norm_num

private theorem ecPrime30577 : Nat.Prime 30577 := by norm_num

private theorem ecPrime383 : Nat.Prime 383 := by norm_num

private theorem ecPrime558121 : Nat.Prime 558121 := by norm_num

private theorem ecPrime32371019 : Nat.Prime 32371019 := by
  refine fastPratt 32371019 2 25 [2, 29, 558121] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime558121

private theorem ecPrime1190217626593 : Nat.Prime 1190217626593 := by
  refine fastPratt 1190217626593 5 41 [2, 2, 2, 2, 2, 3, 383, 32371019] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime383 | exact ecPrime32371019

private theorem ecPrime1272796600381222999644113 : Nat.Prime 1272796600381222999644113 := by
  refine fastPratt 1272796600381222999644113 3 81 [2, 2, 2, 2, 601, 3637, 30577, 1190217626593] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime601 | exact ecPrime3637 | exact ecPrime30577 | exact ecPrime1190217626593

private theorem ecPrime590577622576887471834868433 : Nat.Prime 590577622576887471834868433 := by
  refine fastPratt 590577622576887471834868433 3 89 [2, 2, 2, 2, 29, 1272796600381222999644113] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime1272796600381222999644113

private theorem ecPrime4753906199917339053916871068158504938741 : Nat.Prime 4753906199917339053916871068158504938741 := by
  refine fastPratt 4753906199917339053916871068158504938741 2 132 [2, 2, 5, 150589, 2672701, 590577622576887471834868433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime150589 | exact ecPrime2672701 | exact ecPrime590577622576887471834868433

private theorem ecPrime24283153880048314289429299933711580720009855296957747 : Nat.Prime 24283153880048314289429299933711580720009855296957747 := by
  refine fastPratt 24283153880048314289429299933711580720009855296957747 3 175 [2, 3, 31, 27462592921, 4753906199917339053916871068158504938741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime27462592921 | exact ecPrime4753906199917339053916871068158504938741

private theorem ecPrime308396054276613591475752109158137075144125162271363386901 : Nat.Prime 308396054276613591475752109158137075144125162271363386901 := by
  refine fastPratt 308396054276613591475752109158137075144125162271363386901 2 188 [2, 2, 5, 5, 127, 24283153880048314289429299933711580720009855296957747] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime127 | exact ecPrime24283153880048314289429299933711580720009855296957747

public theorem primeLeaf : Nat.Prime 308396054276613591475752109158137075144125162271363386901 := ecPrime308396054276613591475752109158137075144125162271363386901

end TailCertificate.DNew.P1032F3

public theorem TailCertificate.DNew.prime_308396054276613591475752109158137075144125162271363386901 : Nat.Prime 308396054276613591475752109158137075144125162271363386901 := TailCertificate.DNew.P1032F3.primeLeaf

#print axioms TailCertificate.DNew.prime_308396054276613591475752109158137075144125162271363386901

