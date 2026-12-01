module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2823F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime83939 : Nat.Prime 83939 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime8389 : Nat.Prime 8389 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime1037261 : Nat.Prime 1037261 := by
  refine fastPratt 1037261 2 20 [2, 2, 5, 7, 31, 239] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime31 | exact ecPrime239

private theorem ecPrime83594938513 : Nat.Prime 83594938513 := by
  refine fastPratt 83594938513 5 37 [2, 2, 2, 2, 3, 23, 73, 1037261] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime73 | exact ecPrime1037261

private theorem ecPrime315575072633500651 : Nat.Prime 315575072633500651 := by
  refine fastPratt 315575072633500651 3 59 [2, 3, 3, 5, 5, 8389, 83594938513] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime8389 | exact ecPrime83594938513

private theorem ecPrime82680669029977170563 : Nat.Prime 82680669029977170563 := by
  refine fastPratt 82680669029977170563 2 67 [2, 131, 315575072633500651] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime131 | exact ecPrime315575072633500651

private theorem ecPrime37185230887155465431158066207 : Nat.Prime 37185230887155465431158066207 := by
  refine fastPratt 37185230887155465431158066207 3 95 [2, 3, 19, 47, 83939, 82680669029977170563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime47 | exact ecPrime83939 | exact ecPrime82680669029977170563

public theorem primeLeaf : Nat.Prime 37185230887155465431158066207 := ecPrime37185230887155465431158066207

end TailCertificate.DNew.P2823F0

public theorem TailCertificate.DNew.prime_37185230887155465431158066207 : Nat.Prime 37185230887155465431158066207 := TailCertificate.DNew.P2823F0.primeLeaf

#print axioms TailCertificate.DNew.prime_37185230887155465431158066207


namespace TailCertificate.DNew.P2823F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime1373 : Nat.Prime 1373 := by norm_num

private theorem ecPrime13171 : Nat.Prime 13171 := by norm_num

private theorem ecPrime28517 : Nat.Prime 28517 := by norm_num

private theorem ecPrime8623 : Nat.Prime 8623 := by norm_num

private theorem ecPrime10463 : Nat.Prime 10463 := by norm_num

private theorem ecPrime191533 : Nat.Prime 191533 := by norm_num

private theorem ecPrime367743361 : Nat.Prime 367743361 := by
  refine fastPratt 367743361 11 29 [2, 2, 2, 2, 2, 2, 2, 3, 5, 191533] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime191533

private theorem ecPrime66357413265822179 : Nat.Prime 66357413265822179 := by
  refine fastPratt 66357413265822179 2 56 [2, 8623, 10463, 367743361] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime8623 | exact ecPrime10463 | exact ecPrime367743361

private theorem ecPrime68440404294711602578975136339 : Nat.Prime 68440404294711602578975136339 := by
  refine fastPratt 68440404294711602578975136339 2 96 [2, 1373, 13171, 28517, 66357413265822179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1373 | exact ecPrime13171 | exact ecPrime28517 | exact ecPrime66357413265822179

private theorem ecPrime151937697534259757725324802672581 : Nat.Prime 151937697534259757725324802672581 := by
  refine fastPratt 151937697534259757725324802672581 7 107 [2, 2, 3, 5, 37, 68440404294711602578975136339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime37 | exact ecPrime68440404294711602578975136339

public theorem primeLeaf : Nat.Prime 151937697534259757725324802672581 := ecPrime151937697534259757725324802672581

end TailCertificate.DNew.P2823F1

public theorem TailCertificate.DNew.prime_151937697534259757725324802672581 : Nat.Prime 151937697534259757725324802672581 := TailCertificate.DNew.P2823F1.primeLeaf

#print axioms TailCertificate.DNew.prime_151937697534259757725324802672581


namespace TailCertificate.DNew.P2823F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime2953 : Nat.Prime 2953 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime34471 : Nat.Prime 34471 := by norm_num

private theorem ecPrime1240957 : Nat.Prime 1240957 := by
  refine fastPratt 1240957 6 21 [2, 2, 3, 3, 34471] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime34471

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime114089 : Nat.Prime 114089 := by norm_num

private theorem ecPrime2281781 : Nat.Prime 2281781 := by
  refine fastPratt 2281781 3 22 [2, 2, 5, 114089] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime114089

private theorem ecPrime13690687 : Nat.Prime 13690687 := by
  refine fastPratt 13690687 3 24 [2, 3, 2281781] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2281781

private theorem ecPrime136906871 : Nat.Prime 136906871 := by
  refine fastPratt 136906871 17 28 [2, 5, 13690687] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13690687

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime523 : Nat.Prime 523 := by norm_num

private theorem ecPrime808579 : Nat.Prime 808579 := by norm_num

private theorem ecPrime148401995749792472331634127 : Nat.Prime 148401995749792472331634127 := by
  refine blsCheck 148401995749792472331634127 106360774498520395968450290 126020271466 70742049707 9344 70742049706 37 [2, 149, 523, 808579] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime149 | exact ecPrime523 | exact ecPrime808579

private theorem ecPrime13124945365815563540935654308273754583 : Nat.Prime 13124945365815563540935654308273754583 := by
  refine fastPratt 13124945365815563540935654308273754583 5 124 [2, 17, 19, 136906871, 148401995749792472331634127] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime19 | exact ecPrime136906871 | exact ecPrime148401995749792472331634127

private theorem ecPrime35591755073944941467418232733187910104538741539821 : Nat.Prime 35591755073944941467418232733187910104538741539821 := by
  refine fastPratt 35591755073944941467418232733187910104538741539821 2 165 [2, 2, 5, 37, 2953, 1240957, 13124945365815563540935654308273754583] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime2953 | exact ecPrime1240957 | exact ecPrime13124945365815563540935654308273754583

private theorem ecPrime110049706688637759017257175611017018043233788841126533 : Nat.Prime 110049706688637759017257175611017018043233788841126533 := by
  refine fastPratt 110049706688637759017257175611017018043233788841126533 2 177 [2, 2, 773, 35591755073944941467418232733187910104538741539821] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime773 | exact ecPrime35591755073944941467418232733187910104538741539821

public theorem primeLeaf : Nat.Prime 110049706688637759017257175611017018043233788841126533 := ecPrime110049706688637759017257175611017018043233788841126533

end TailCertificate.DNew.P2823F2

public theorem TailCertificate.DNew.prime_110049706688637759017257175611017018043233788841126533 : Nat.Prime 110049706688637759017257175611017018043233788841126533 := TailCertificate.DNew.P2823F2.primeLeaf

#print axioms TailCertificate.DNew.prime_110049706688637759017257175611017018043233788841126533

