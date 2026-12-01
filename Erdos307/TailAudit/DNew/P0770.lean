module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0770F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime46499 : Nat.Prime 46499 := by norm_num

public theorem primeLeaf : Nat.Prime 46499 := ecPrime46499

end TailCertificate.DNew.P0770F0

public theorem TailCertificate.DNew.prime_46499 : Nat.Prime 46499 := TailCertificate.DNew.P0770F0.primeLeaf

#print axioms TailCertificate.DNew.prime_46499


namespace TailCertificate.DNew.P0770F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime60427 : Nat.Prime 60427 := by norm_num

private theorem ecPrime346850981 : Nat.Prime 346850981 := by
  refine fastPratt 346850981 3 29 [2, 2, 5, 7, 41, 60427] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime41 | exact ecPrime60427

private theorem ecPrime749198118961 : Nat.Prime 749198118961 := by
  refine fastPratt 749198118961 7 40 [2, 2, 2, 2, 3, 3, 3, 5, 346850981] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime346850981

public theorem primeLeaf : Nat.Prime 749198118961 := ecPrime749198118961

end TailCertificate.DNew.P0770F1

public theorem TailCertificate.DNew.prime_749198118961 : Nat.Prime 749198118961 := TailCertificate.DNew.P0770F1.primeLeaf

#print axioms TailCertificate.DNew.prime_749198118961


namespace TailCertificate.DNew.P0770F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime1181 : Nat.Prime 1181 := by norm_num

private theorem ecPrime3176891 : Nat.Prime 3176891 := by
  refine fastPratt 3176891 6 22 [2, 5, 269, 1181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime269 | exact ecPrime1181

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime300593 : Nat.Prime 300593 := by norm_num

private theorem ecPrime223641193 : Nat.Prime 223641193 := by
  refine fastPratt 223641193 7 28 [2, 2, 2, 3, 31, 300593] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime300593

private theorem ecPrime1341847159 : Nat.Prime 1341847159 := by
  refine fastPratt 1341847159 3 31 [2, 3, 223641193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime223641193

private theorem ecPrime161990282186501423 : Nat.Prime 161990282186501423 := by
  refine fastPratt 161990282186501423 5 58 [2, 19, 3176891, 1341847159] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime3176891 | exact ecPrime1341847159

private theorem ecPrime806711605288777086541 : Nat.Prime 806711605288777086541 := by
  refine fastPratt 806711605288777086541 2 70 [2, 2, 3, 5, 83, 161990282186501423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime83 | exact ecPrime161990282186501423

public theorem primeLeaf : Nat.Prime 806711605288777086541 := ecPrime806711605288777086541

end TailCertificate.DNew.P0770F2

public theorem TailCertificate.DNew.prime_806711605288777086541 : Nat.Prime 806711605288777086541 := TailCertificate.DNew.P0770F2.primeLeaf

#print axioms TailCertificate.DNew.prime_806711605288777086541


namespace TailCertificate.DNew.P0770F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime12421 : Nat.Prime 12421 := by norm_num

private theorem ecPrime59024593 : Nat.Prime 59024593 := by
  refine fastPratt 59024593 10 26 [2, 2, 2, 2, 3, 3, 3, 11, 12421] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime12421

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime464699 : Nat.Prime 464699 := by norm_num

private theorem ecPrime394064753 : Nat.Prime 394064753 := by
  refine fastPratt 394064753 3 29 [2, 2, 2, 2, 53, 464699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime464699

private theorem ecPrime161282741720678025123461955163 : Nat.Prime 161282741720678025123461955163 := by
  refine partialOrder 161282741720678025123461955163 60369774192165519919947976576 976899489781762218 60 [2, 3, 7, 59024593, 394064753] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime59024593 | exact ecPrime394064753

public theorem primeLeaf : Nat.Prime 161282741720678025123461955163 := ecPrime161282741720678025123461955163

end TailCertificate.DNew.P0770F3

public theorem TailCertificate.DNew.prime_161282741720678025123461955163 : Nat.Prime 161282741720678025123461955163 := TailCertificate.DNew.P0770F3.primeLeaf

#print axioms TailCertificate.DNew.prime_161282741720678025123461955163


namespace TailCertificate.DNew.P0770F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime380377 : Nat.Prime 380377 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime24919 : Nat.Prime 24919 := by norm_num

private theorem ecPrime615549139 : Nat.Prime 615549139 := by
  refine fastPratt 615549139 7 30 [2, 3, 23, 179, 24919] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime179 | exact ecPrime24919

private theorem ecPrime119551691888748283158511971598601 : Nat.Prime 119551691888748283158511971598601 := by
  refine blsCheck 119551691888748283158511971598601 30654253569431456970078702859501 8801983358216600 4780374960735171 1 4780374960735170 53 [2, 2, 2, 5, 5, 19, 53, 71, 615549139] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime53 | exact ecPrime71 | exact ecPrime615549139

private theorem ecPrime2780051159902896646246303832768006188242319 : Nat.Prime 2780051159902896646246303832768006188242319 := by
  refine fastPratt 2780051159902896646246303832768006188242319 3 141 [2, 3, 23, 443, 380377, 119551691888748283158511971598601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime443 | exact ecPrime380377 | exact ecPrime119551691888748283158511971598601

public theorem primeLeaf : Nat.Prime 2780051159902896646246303832768006188242319 := ecPrime2780051159902896646246303832768006188242319

end TailCertificate.DNew.P0770F4

public theorem TailCertificate.DNew.prime_2780051159902896646246303832768006188242319 : Nat.Prime 2780051159902896646246303832768006188242319 := TailCertificate.DNew.P0770F4.primeLeaf

#print axioms TailCertificate.DNew.prime_2780051159902896646246303832768006188242319

