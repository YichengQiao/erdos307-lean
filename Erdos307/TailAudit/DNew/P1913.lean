module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1913F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime4093 : Nat.Prime 4093 := by norm_num

private theorem ecPrime29873 : Nat.Prime 29873 := by norm_num

private theorem ecPrime881 : Nat.Prime 881 := by norm_num

private theorem ecPrime883 : Nat.Prime 883 := by norm_num

private theorem ecPrime1555847 : Nat.Prime 1555847 := by
  refine fastPratt 1555847 5 21 [2, 881, 883] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime881 | exact ecPrime883

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime677 : Nat.Prime 677 := by norm_num

private theorem ecPrime1181 : Nat.Prime 1181 := by norm_num

private theorem ecPrime23986111 : Nat.Prime 23986111 := by
  refine fastPratt 23986111 3 25 [2, 3, 5, 677, 1181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime677 | exact ecPrime1181

private theorem ecPrime221586642769163980530799338545191603468709042093 : Nat.Prime 221586642769163980530799338545191603468709042093 := by
  refine blsCheck 221586642769163980530799338545191603468709042093 35645623910277960918881450650935261483283704166 18251867223716038168852 3000008837811724775291 665 3000008837811724775290 74 [2, 2, 4093, 29873, 1555847, 23986111] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4093 | exact ecPrime29873 | exact ecPrime1555847 | exact ecPrime23986111

public theorem primeLeaf : Nat.Prime 221586642769163980530799338545191603468709042093 := ecPrime221586642769163980530799338545191603468709042093

end TailCertificate.DNew.P1913F0

public theorem TailCertificate.DNew.prime_221586642769163980530799338545191603468709042093 : Nat.Prime 221586642769163980530799338545191603468709042093 := TailCertificate.DNew.P1913F0.primeLeaf

#print axioms TailCertificate.DNew.prime_221586642769163980530799338545191603468709042093


namespace TailCertificate.DNew.P1913F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime1481 : Nat.Prime 1481 := by norm_num

private theorem ecPrime13963 : Nat.Prime 13963 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime173099 : Nat.Prime 173099 := by norm_num

private theorem ecPrime2077189 : Nat.Prime 2077189 := by
  refine fastPratt 2077189 2 21 [2, 2, 3, 173099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime173099

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime908543 : Nat.Prime 908543 := by norm_num

private theorem ecPrime45942544779188432419081 : Nat.Prime 45942544779188432419081 := by
  refine blsCheck 45942544779188432419081 9177688213887850715162 981226440 369957377 47717 369957376 30 [2, 2, 2, 3, 3, 3, 5, 908543] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime908543

private theorem ecPrime258801361513388176112757649050413824178407968340235041794279893 : Nat.Prime 258801361513388176112757649050413824178407968340235041794279893 := by
  refine partialOrder 258801361513388176112757649050413824178407968340235041794279893 5757059019529255186626977232956231911587685442813553346726483 2186576208216214094690042280488689421516 131 [2, 2, 277, 1481, 13963, 2077189, 45942544779188432419081] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime277 | exact ecPrime1481 | exact ecPrime13963 | exact ecPrime2077189 | exact ecPrime45942544779188432419081

public theorem primeLeaf : Nat.Prime 258801361513388176112757649050413824178407968340235041794279893 := ecPrime258801361513388176112757649050413824178407968340235041794279893

end TailCertificate.DNew.P1913F1

public theorem TailCertificate.DNew.prime_258801361513388176112757649050413824178407968340235041794279893 : Nat.Prime 258801361513388176112757649050413824178407968340235041794279893 := TailCertificate.DNew.P1913F1.primeLeaf

#print axioms TailCertificate.DNew.prime_258801361513388176112757649050413824178407968340235041794279893

