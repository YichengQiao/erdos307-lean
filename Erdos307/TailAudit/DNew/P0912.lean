module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0912F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime733 : Nat.Prime 733 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime84859 : Nat.Prime 84859 := by norm_num

private theorem ecPrime33785931979 : Nat.Prime 33785931979 := by
  refine fastPratt 33785931979 2 35 [2, 3, 3, 3, 73, 101, 84859] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime73 | exact ecPrime101 | exact ecPrime84859

private theorem ecPrime31204011057164821 : Nat.Prime 31204011057164821 := by
  refine fastPratt 31204011057164821 6 55 [2, 2, 3, 3, 5, 7, 733, 33785931979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime733 | exact ecPrime33785931979

public theorem primeLeaf : Nat.Prime 31204011057164821 := ecPrime31204011057164821

end TailCertificate.DNew.P0912F0

public theorem TailCertificate.DNew.prime_31204011057164821 : Nat.Prime 31204011057164821 := TailCertificate.DNew.P0912F0.primeLeaf

#print axioms TailCertificate.DNew.prime_31204011057164821


namespace TailCertificate.DNew.P0912F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime719 : Nat.Prime 719 := by norm_num

private theorem ecPrime2687 : Nat.Prime 2687 := by norm_num

private theorem ecPrime23183437 : Nat.Prime 23183437 := by
  refine fastPratt 23183437 11 25 [2, 2, 3, 719, 2687] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime719 | exact ecPrime2687

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime53899 : Nat.Prime 53899 := by norm_num

private theorem ecPrime26746956981655650571661633 : Nat.Prime 26746956981655650571661633 := by
  refine blsCheck 26746956981655650571661633 19299070204849884303599442 720953024 369248511 51458893 369248510 30 [2, 2, 2, 2, 2, 2, 11, 19, 53899] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime53899

private theorem ecPrime189746435990532722800972224915622027 : Nat.Prime 189746435990532722800972224915622027 := by
  refine fastPratt 189746435990532722800972224915622027 2 118 [2, 3, 3, 17, 23183437, 26746956981655650571661633] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime23183437 | exact ecPrime26746956981655650571661633

public theorem primeLeaf : Nat.Prime 189746435990532722800972224915622027 := ecPrime189746435990532722800972224915622027

end TailCertificate.DNew.P0912F1

public theorem TailCertificate.DNew.prime_189746435990532722800972224915622027 : Nat.Prime 189746435990532722800972224915622027 := TailCertificate.DNew.P0912F1.primeLeaf

#print axioms TailCertificate.DNew.prime_189746435990532722800972224915622027


namespace TailCertificate.DNew.P0912F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime26189 : Nat.Prime 26189 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime677 : Nat.Prime 677 := by norm_num

private theorem ecPrime8623 : Nat.Prime 8623 := by norm_num

private theorem ecPrime473743 : Nat.Prime 473743 := by norm_num

private theorem ecPrime2842459 : Nat.Prime 2842459 := by
  refine fastPratt 2842459 2 22 [2, 3, 473743] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime473743

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime53000977 : Nat.Prime 53000977 := by
  refine fastPratt 53000977 10 26 [2, 2, 2, 2, 3, 7, 233, 677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime233 | exact ecPrime677

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime22689409 : Nat.Prime 22689409 := by
  refine fastPratt 22689409 13 25 [2, 2, 2, 2, 2, 2, 2, 3, 7, 23, 367] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime23 | exact ecPrime367

private theorem ecPrime90757637 : Nat.Prime 90757637 := by
  refine fastPratt 90757637 2 27 [2, 2, 22689409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime22689409

private theorem ecPrime3022441930772982522740605559 : Nat.Prime 3022441930772982522740605559 := by
  refine partialOrder 3022441930772982522740605559 291310879869979477715893754 67343408036958886 56 [2, 7, 53000977, 90757637] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime53000977 | exact ecPrime90757637

private theorem ecPrime113344902089864361187523142071352021753391 : Nat.Prime 113344902089864361187523142071352021753391 := by
  refine fastPratt 113344902089864361187523142071352021753391 3 137 [2, 3, 3, 5, 17, 8623, 2842459, 3022441930772982522740605559] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime8623 | exact ecPrime2842459 | exact ecPrime3022441930772982522740605559

private theorem ecPrime551680376475367596215785576862168619828533299105291 : Nat.Prime 551680376475367596215785576862168619828533299105291 := by
  refine fastPratt 551680376475367596215785576862168619828533299105291 3 169 [2, 3, 3, 5, 17, 37, 127, 677, 113344902089864361187523142071352021753391] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime37 | exact ecPrime127 | exact ecPrime677 | exact ecPrime113344902089864361187523142071352021753391

private theorem ecPrime3323030197288082454777897948661966816478575471161747179771 : Nat.Prime 3323030197288082454777897948661966816478575471161747179771 := by
  refine fastPratt 3323030197288082454777897948661966816478575471161747179771 2 192 [2, 5, 23, 26189, 551680376475367596215785576862168619828533299105291] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime26189 | exact ecPrime551680376475367596215785576862168619828533299105291

public theorem primeLeaf : Nat.Prime 3323030197288082454777897948661966816478575471161747179771 := ecPrime3323030197288082454777897948661966816478575471161747179771

end TailCertificate.DNew.P0912F2

public theorem TailCertificate.DNew.prime_3323030197288082454777897948661966816478575471161747179771 : Nat.Prime 3323030197288082454777897948661966816478575471161747179771 := TailCertificate.DNew.P0912F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3323030197288082454777897948661966816478575471161747179771

