module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0375F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime46337 : Nat.Prime 46337 := by norm_num

public theorem primeLeaf : Nat.Prime 46337 := ecPrime46337

end TailCertificate.DNew.P0375F0

public theorem TailCertificate.DNew.prime_46337 : Nat.Prime 46337 := TailCertificate.DNew.P0375F0.primeLeaf

#print axioms TailCertificate.DNew.prime_46337


namespace TailCertificate.DNew.P0375F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime199267 : Nat.Prime 199267 := by norm_num

public theorem primeLeaf : Nat.Prime 199267 := ecPrime199267

end TailCertificate.DNew.P0375F1

public theorem TailCertificate.DNew.prime_199267 : Nat.Prime 199267 := TailCertificate.DNew.P0375F1.primeLeaf

#print axioms TailCertificate.DNew.prime_199267


namespace TailCertificate.DNew.P0375F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime304440337 : Nat.Prime 304440337 := by
  refine fastPratt 304440337 5 29 [2, 2, 2, 2, 3, 3, 3, 31, 127, 179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime127 | exact ecPrime179

public theorem primeLeaf : Nat.Prime 304440337 := ecPrime304440337

end TailCertificate.DNew.P0375F2

public theorem TailCertificate.DNew.prime_304440337 : Nat.Prime 304440337 := TailCertificate.DNew.P0375F2.primeLeaf

#print axioms TailCertificate.DNew.prime_304440337


namespace TailCertificate.DNew.P0375F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime15077 : Nat.Prime 15077 := by norm_num

private theorem ecPrime366672641 : Nat.Prime 366672641 := by
  refine fastPratt 366672641 3 29 [2, 2, 2, 2, 2, 2, 2, 2, 5, 19, 15077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime15077

public theorem primeLeaf : Nat.Prime 366672641 := ecPrime366672641

end TailCertificate.DNew.P0375F3

public theorem TailCertificate.DNew.prime_366672641 : Nat.Prime 366672641 := TailCertificate.DNew.P0375F3.primeLeaf

#print axioms TailCertificate.DNew.prime_366672641


namespace TailCertificate.DNew.P0375F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5669 : Nat.Prime 5669 := by norm_num

private theorem ecPrime302609 : Nat.Prime 302609 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime114761 : Nat.Prime 114761 := by norm_num

private theorem ecPrime43379659 : Nat.Prime 43379659 := by
  refine fastPratt 43379659 2 26 [2, 3, 3, 3, 7, 114761] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime114761

private theorem ecPrime52249419804256487996763775987123 : Nat.Prime 52249419804256487996763775987123 := by
  refine partialOrder 52249419804256487996763775987123 43145238380871938328366653525313 446504336884478634 59 [2, 3, 5669, 302609, 43379659] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5669 | exact ecPrime302609 | exact ecPrime43379659

public theorem primeLeaf : Nat.Prime 52249419804256487996763775987123 := ecPrime52249419804256487996763775987123

end TailCertificate.DNew.P0375F4

public theorem TailCertificate.DNew.prime_52249419804256487996763775987123 : Nat.Prime 52249419804256487996763775987123 := TailCertificate.DNew.P0375F4.primeLeaf

#print axioms TailCertificate.DNew.prime_52249419804256487996763775987123


namespace TailCertificate.DNew.P0375F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime1627 : Nat.Prime 1627 := by norm_num

private theorem ecPrime376770899 : Nat.Prime 376770899 := by
  refine fastPratt 376770899 2 29 [2, 7, 7, 17, 139, 1627] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime139 | exact ecPrime1627

private theorem ecPrime151 : Nat.Prime 151 := by norm_num

private theorem ecPrime593 : Nat.Prime 593 := by norm_num

private theorem ecPrime158507 : Nat.Prime 158507 := by norm_num

private theorem ecPrime1503914417 : Nat.Prime 1503914417 := by
  refine fastPratt 1503914417 3 31 [2, 2, 2, 2, 593, 158507] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime593 | exact ecPrime158507

private theorem ecPrime1913 : Nat.Prime 1913 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime133213 : Nat.Prime 133213 := by norm_num

private theorem ecPrime1598557 : Nat.Prime 1598557 := by
  refine fastPratt 1598557 5 21 [2, 2, 3, 133213] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime133213

private theorem ecPrime44759597 : Nat.Prime 44759597 := by
  refine fastPratt 44759597 2 26 [2, 2, 7, 1598557] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1598557

private theorem ecPrime5997785999 : Nat.Prime 5997785999 := by
  refine fastPratt 5997785999 7 33 [2, 67, 44759597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime44759597

private theorem ecPrime114737646160871 : Nat.Prime 114737646160871 := by
  refine fastPratt 114737646160871 13 47 [2, 5, 1913, 5997785999] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1913 | exact ecPrime5997785999

private theorem ecPrime601182940205214661321339650423314011217977 : Nat.Prime 601182940205214661321339650423314011217977 := by
  refine partialOrder 601182940205214661321339650423314011217977 388685261461477820440403488994309463991681 625341495247938439794198168 90 [2, 2, 2, 3, 151, 1503914417, 114737646160871] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime151 | exact ecPrime1503914417 | exact ecPrime114737646160871

private theorem ecPrime13209960372776020632352143676263377613002896045937157361 : Nat.Prime 13209960372776020632352143676263377613002896045937157361 := by
  refine fastPratt 13209960372776020632352143676263377613002896045937157361 22 184 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 376770899, 601182940205214661321339650423314011217977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime376770899 | exact ecPrime601182940205214661321339650423314011217977

public theorem primeLeaf : Nat.Prime 13209960372776020632352143676263377613002896045937157361 := ecPrime13209960372776020632352143676263377613002896045937157361

end TailCertificate.DNew.P0375F5

public theorem TailCertificate.DNew.prime_13209960372776020632352143676263377613002896045937157361 : Nat.Prime 13209960372776020632352143676263377613002896045937157361 := TailCertificate.DNew.P0375F5.primeLeaf

#print axioms TailCertificate.DNew.prime_13209960372776020632352143676263377613002896045937157361

