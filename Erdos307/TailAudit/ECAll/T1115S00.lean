module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T1115
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime655111 : Nat.Prime 655111 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime22511 : Nat.Prime 22511 := by norm_num

private theorem ecPrime38538833 : Nat.Prime 38538833 := by
  refine fastPratt 38538833 3 26 [2, 2, 2, 2, 107, 22511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime107 | exact ecPrime22511

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime4099 : Nat.Prime 4099 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime15493 : Nat.Prime 15493 := by norm_num

private theorem ecPrime11247919 : Nat.Prime 11247919 := by
  refine fastPratt 11247919 3 24 [2, 3, 11, 11, 15493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime15493

private theorem ecPrime991 : Nat.Prime 991 := by norm_num

private theorem ecPrime109267 : Nat.Prime 109267 := by norm_num

private theorem ecPrime4331343881 : Nat.Prime 4331343881 := by
  refine fastPratt 4331343881 3 33 [2, 2, 2, 5, 991, 109267] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime991 | exact ecPrime109267

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime607 : Nat.Prime 607 := by norm_num

private theorem ecPrime859 : Nat.Prime 859 := by norm_num

private theorem ecPrime11471087 : Nat.Prime 11471087 := by
  refine fastPratt 11471087 5 24 [2, 11, 607, 859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime607 | exact ecPrime859

private theorem ecPrime11172838739 : Nat.Prime 11172838739 := by
  refine fastPratt 11172838739 2 34 [2, 487, 11471087] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime487 | exact ecPrime11471087

private theorem ecPrime12772350310981705421675161768747543778325068646414844705693456642898853807322816676389884931 : Nat.Prime 12772350310981705421675161768747543778325068646414844705693456642898853807322816676389884931 := by
  refine blsCheck 12772350310981705421675161768747543778325068646414844705693456642898853807322816676389884931 7751308714019465725341071165317917913893647303719052317199620685681190759943975840868684622 70174877241005946388683606488048683410 21803022017982170140122372067452881573 2593626879338010 21803022017982170140122372067452881572 126 [2, 3, 5, 53, 131, 151, 4099, 11247919, 4331343881, 11172838739] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime53 | exact ecPrime131 | exact ecPrime151 | exact ecPrime4099 | exact ecPrime11247919 | exact ecPrime4331343881 | exact ecPrime11172838739

private theorem ecPrime100609471324793756908595051459848063775828211092910897072723194703452082274348726741891574815418877604192537 : Nat.Prime 100609471324793756908595051459848063775828211092910897072723194703452082274348726741891574815418877604192537 := by
  refine fastPratt 100609471324793756908595051459848063775828211092910897072723194703452082274348726741891574815418877604192537 5 356 [2, 2, 2, 3, 13, 655111, 38538833, 12772350310981705421675161768747543778325068646414844705693456642898853807322816676389884931] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime655111 | exact ecPrime38538833 | exact ecPrime12772350310981705421675161768747543778325068646414844705693456642898853807322816676389884931

public theorem hybridPrime100609471324793756908595051459848063775828211092910897072723194703452082274348726741891574815418877604192537 : Nat.Prime 100609471324793756908595051459848063775828211092910897072723194703452082274348726741891574815418877604192537 := ecPrime100609471324793756908595051459848063775828211092910897072723194703452082274348726741891574815418877604192537

end TailCertificate.ECAll.T1115
