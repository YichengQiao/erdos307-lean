module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T1131
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime12829 : Nat.Prime 12829 := by norm_num

private theorem ecPrime1051979 : Nat.Prime 1051979 := by
  refine fastPratt 1051979 2 21 [2, 41, 12829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime12829

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime55057 : Nat.Prime 55057 := by norm_num

private theorem ecPrime4955131 : Nat.Prime 4955131 := by
  refine fastPratt 4955131 3 23 [2, 3, 3, 5, 55057] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime55057

private theorem ecPrime475692577 : Nat.Prime 475692577 := by
  refine fastPratt 475692577 5 29 [2, 2, 2, 2, 2, 3, 4955131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4955131

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime13327 : Nat.Prime 13327 := by norm_num

private theorem ecPrime455033 : Nat.Prime 455033 := by norm_num

private theorem ecPrime865493 : Nat.Prime 865493 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime152203 : Nat.Prime 152203 := by norm_num

private theorem ecPrime201516773 : Nat.Prime 201516773 := by
  refine fastPratt 201516773 2 28 [2, 2, 331, 152203] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime331 | exact ecPrime152203

private theorem ecPrime1085091633776272438553696667575772992929738516416776280678077 : Nat.Prime 1085091633776272438553696667575772992929738516416776280678077 := by
  refine blsCheck 1085091633776272438553696667575772992929738516416776280678077 894539813896953101351409659016292646842723169493420264052534 300378186677104526636433316 156684238995796437760326483 12026233 156684238995796437760326482 88 [2, 2, 71, 13327, 455033, 865493, 201516773] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime71 | exact ecPrime13327 | exact ecPrime455033 | exact ecPrime865493 | exact ecPrime201516773

private theorem ecPrime872413673556123040597172120730921486315509767199088129665173909 : Nat.Prime 872413673556123040597172120730921486315509767199088129665173909 := by
  refine fastPratt 872413673556123040597172120730921486315509767199088129665173909 2 210 [2, 2, 3, 67, 1085091633776272438553696667575772992929738516416776280678077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime67 | exact ecPrime1085091633776272438553696667575772992929738516416776280678077

private theorem ecPrime102157855117211557028550184620968911360901459517592313970427654317799972739479399 : Nat.Prime 102157855117211557028550184620968911360901459517592313970427654317799972739479399 := by
  refine fastPratt 102157855117211557028550184620968911360901459517592313970427654317799972739479399 12 266 [2, 3, 3, 13, 1051979, 475692577, 872413673556123040597172120730921486315509767199088129665173909] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1051979 | exact ecPrime475692577 | exact ecPrime872413673556123040597172120730921486315509767199088129665173909

public theorem hybridPrime102157855117211557028550184620968911360901459517592313970427654317799972739479399 : Nat.Prime 102157855117211557028550184620968911360901459517592313970427654317799972739479399 := ecPrime102157855117211557028550184620968911360901459517592313970427654317799972739479399

end TailCertificate.ECAll.T1131
