module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1927F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime499 : Nat.Prime 499 := by norm_num

private theorem ecPrime11910133 : Nat.Prime 11910133 := by
  refine fastPratt 11910133 2 24 [2, 2, 3, 3, 3, 13, 17, 499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime17 | exact ecPrime499

private theorem ecPrime71460799 : Nat.Prime 71460799 := by
  refine fastPratt 71460799 3 27 [2, 3, 11910133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11910133

private theorem ecPrime197231805241 : Nat.Prime 197231805241 := by
  refine fastPratt 197231805241 37 38 [2, 2, 2, 3, 5, 23, 71460799] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime71460799

public theorem primeLeaf : Nat.Prime 197231805241 := ecPrime197231805241

end TailCertificate.DNew.P1927F0

public theorem TailCertificate.DNew.prime_197231805241 : Nat.Prime 197231805241 := TailCertificate.DNew.P1927F0.primeLeaf

#print axioms TailCertificate.DNew.prime_197231805241


namespace TailCertificate.DNew.P1927F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2927 : Nat.Prime 2927 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime55901 : Nat.Prime 55901 := by norm_num

private theorem ecPrime84522313 : Nat.Prime 84522313 := by
  refine fastPratt 84522313 11 27 [2, 2, 2, 3, 3, 3, 7, 55901] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime55901

private theorem ecPrime143660208781337 : Nat.Prime 143660208781337 := by
  refine fastPratt 143660208781337 3 48 [2, 2, 2, 13, 59, 277, 84522313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime59 | exact ecPrime277 | exact ecPrime84522313

private theorem ecPrime14022385658728741897 : Nat.Prime 14022385658728741897 := by
  refine fastPratt 14022385658728741897 5 64 [2, 2, 2, 3, 7, 7, 83, 143660208781337] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime83 | exact ecPrime143660208781337

private theorem ecPrime1723827958570159156365799 : Nat.Prime 1723827958570159156365799 := by
  refine fastPratt 1723827958570159156365799 3 81 [2, 3, 7, 2927, 14022385658728741897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime2927 | exact ecPrime14022385658728741897

public theorem primeLeaf : Nat.Prime 1723827958570159156365799 := ecPrime1723827958570159156365799

end TailCertificate.DNew.P1927F1

public theorem TailCertificate.DNew.prime_1723827958570159156365799 : Nat.Prime 1723827958570159156365799 := TailCertificate.DNew.P1927F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1723827958570159156365799


namespace TailCertificate.DNew.P1927F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime18743 : Nat.Prime 18743 := by norm_num

private theorem ecPrime54367 : Nat.Prime 54367 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3467 : Nat.Prime 3467 := by norm_num

private theorem ecPrime54949 : Nat.Prime 54949 := by norm_num

private theorem ecPrime554759828897 : Nat.Prime 554759828897 := by
  refine fastPratt 554759828897 3 40 [2, 2, 2, 2, 2, 7, 13, 3467, 54949] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime3467 | exact ecPrime54949

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime8951 : Nat.Prime 8951 := by norm_num

private theorem ecPrime1450063 : Nat.Prime 1450063 := by
  refine fastPratt 1450063 3 21 [2, 3, 3, 3, 3, 8951] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime8951

private theorem ecPrime89159246447233 : Nat.Prime 89159246447233 := by
  refine fastPratt 89159246447233 10 47 [2, 2, 2, 2, 2, 2, 2, 3, 13, 109, 113, 1450063] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime109 | exact ecPrime113 | exact ecPrime1450063

private theorem ecPrime30146000467151455591816361341247804130570805765096637800282164744495506147 : Nat.Prime 30146000467151455591816361341247804130570805765096637800282164744495506147 := by
  refine blsCheck 30146000467151455591816361341247804130570805765096637800282164744495506147 180438610807884648886840765857485383983111113465396551922792436542538439 100803558770044490513124904441305362 73551358587708599705163741521222941 2966 73551358587708599705163741521222940 117 [2, 18743, 54367, 554759828897, 89159246447233] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime18743 | exact ecPrime54367 | exact ecPrime554759828897 | exact ecPrime89159246447233

public theorem primeLeaf : Nat.Prime 30146000467151455591816361341247804130570805765096637800282164744495506147 := ecPrime30146000467151455591816361341247804130570805765096637800282164744495506147

end TailCertificate.DNew.P1927F2

public theorem TailCertificate.DNew.prime_30146000467151455591816361341247804130570805765096637800282164744495506147 : Nat.Prime 30146000467151455591816361341247804130570805765096637800282164744495506147 := TailCertificate.DNew.P1927F2.primeLeaf

#print axioms TailCertificate.DNew.prime_30146000467151455591816361341247804130570805765096637800282164744495506147

