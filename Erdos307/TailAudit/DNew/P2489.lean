module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2489F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19387 : Nat.Prime 19387 := by norm_num

private theorem ecPrime167017 : Nat.Prime 167017 := by norm_num

private theorem ecPrime97138757371 : Nat.Prime 97138757371 := by
  refine fastPratt 97138757371 2 37 [2, 3, 5, 19387, 167017] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19387 | exact ecPrime167017

public theorem primeLeaf : Nat.Prime 97138757371 := ecPrime97138757371

end TailCertificate.DNew.P2489F0

public theorem TailCertificate.DNew.prime_97138757371 : Nat.Prime 97138757371 := TailCertificate.DNew.P2489F0.primeLeaf

#print axioms TailCertificate.DNew.prime_97138757371


namespace TailCertificate.DNew.P2489F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime839 : Nat.Prime 839 := by norm_num

private theorem ecPrime5896493 : Nat.Prime 5896493 := by
  refine fastPratt 5896493 3 23 [2, 2, 7, 251, 839] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime251 | exact ecPrime839

private theorem ecPrime243667229112002184892967 : Nat.Prime 243667229112002184892967 := by
  refine blsCheck 243667229112002184892967 51608783763387981759653 978817838 519084931 254327 519084930 30 [2, 83, 5896493] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime5896493

private theorem ecPrime12183361455600109244648351 : Nat.Prime 12183361455600109244648351 := by
  refine fastPratt 12183361455600109244648351 23 84 [2, 5, 5, 243667229112002184892967] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime243667229112002184892967

public theorem primeLeaf : Nat.Prime 12183361455600109244648351 := ecPrime12183361455600109244648351

end TailCertificate.DNew.P2489F1

public theorem TailCertificate.DNew.prime_12183361455600109244648351 : Nat.Prime 12183361455600109244648351 := TailCertificate.DNew.P2489F1.primeLeaf

#print axioms TailCertificate.DNew.prime_12183361455600109244648351


namespace TailCertificate.DNew.P2489F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime223 : Nat.Prime 223 := by norm_num

private theorem ecPrime947 : Nat.Prime 947 := by norm_num

private theorem ecPrime70181 : Nat.Prime 70181 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime1249 : Nat.Prime 1249 := by norm_num

private theorem ecPrime5835487873 : Nat.Prime 5835487873 := by
  refine fastPratt 5835487873 5 33 [2, 2, 2, 2, 2, 2, 2, 3, 23, 23, 23, 1249] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime1249

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime911 : Nat.Prime 911 := by norm_num

private theorem ecPrime3167 : Nat.Prime 3167 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime48527 : Nat.Prime 48527 := by norm_num

private theorem ecPrime3299837 : Nat.Prime 3299837 := by
  refine fastPratt 3299837 2 22 [2, 2, 17, 48527] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime48527

private theorem ecPrime4284216820201051 : Nat.Prime 4284216820201051 := by
  refine fastPratt 4284216820201051 3 52 [2, 3, 3, 5, 5, 911, 3167, 3299837] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime911 | exact ecPrime3167 | exact ecPrime3299837

private theorem ecPrime1406326402446064534836091555263689828196257866901748103321024714247 : Nat.Prime 1406326402446064534836091555263689828196257866901748103321024714247 := by
  refine blsCheck 1406326402446064534836091555263689828196257866901748103321024714247 286922750310937992015113506582481843325183319170567340003359283284 2950058445351130834817833714 586611585098299677512942999 161593873010 586611585098299677512942998 92 [2, 59, 5835487873, 4284216820201051] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime59 | exact ecPrime5835487873 | exact ecPrime4284216820201051

private theorem ecPrime500232340894618872080534315736777774829273922474670884748099805620244082711209 : Nat.Prime 500232340894618872080534315736777774829273922474670884748099805620244082711209 := by
  refine fastPratt 500232340894618872080534315736777774829273922474670884748099805620244082711209 13 259 [2, 2, 2, 3, 223, 947, 70181, 1406326402446064534836091555263689828196257866901748103321024714247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime223 | exact ecPrime947 | exact ecPrime70181 | exact ecPrime1406326402446064534836091555263689828196257866901748103321024714247

public theorem primeLeaf : Nat.Prime 500232340894618872080534315736777774829273922474670884748099805620244082711209 := ecPrime500232340894618872080534315736777774829273922474670884748099805620244082711209

end TailCertificate.DNew.P2489F2

public theorem TailCertificate.DNew.prime_500232340894618872080534315736777774829273922474670884748099805620244082711209 : Nat.Prime 500232340894618872080534315736777774829273922474670884748099805620244082711209 := TailCertificate.DNew.P2489F2.primeLeaf

#print axioms TailCertificate.DNew.prime_500232340894618872080534315736777774829273922474670884748099805620244082711209

