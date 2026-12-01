module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1974F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime1753 : Nat.Prime 1753 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime1571 : Nat.Prime 1571 := by norm_num

private theorem ecPrime18974539 : Nat.Prime 18974539 := by
  refine fastPratt 18974539 10 25 [2, 3, 3, 11, 61, 1571] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime61 | exact ecPrime1571

private theorem ecPrime3832856879 : Nat.Prime 3832856879 := by
  refine fastPratt 3832856879 11 32 [2, 101, 18974539] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime18974539

private theorem ecPrime476350089927652753 : Nat.Prime 476350089927652753 := by
  refine fastPratt 476350089927652753 11 59 [2, 2, 2, 2, 3, 7, 211, 1753, 3832856879] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime211 | exact ecPrime1753 | exact ecPrime3832856879

public theorem primeLeaf : Nat.Prime 476350089927652753 := ecPrime476350089927652753

end TailCertificate.DNew.P1974F0

public theorem TailCertificate.DNew.prime_476350089927652753 : Nat.Prime 476350089927652753 := TailCertificate.DNew.P1974F0.primeLeaf

#print axioms TailCertificate.DNew.prime_476350089927652753


namespace TailCertificate.DNew.P1974F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime1039 : Nat.Prime 1039 := by norm_num

private theorem ecPrime674248661 : Nat.Prime 674248661 := by
  refine fastPratt 674248661 2 30 [2, 2, 5, 71, 457, 1039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime71 | exact ecPrime457 | exact ecPrime1039

private theorem ecPrime5383564808632139397516232979 : Nat.Prime 5383564808632139397516232979 := by
  refine blsCheck 5383564808632139397516232979 3338410488612707126902715932 6900260796674 467825015335 113 467825015334 43 [2, 7, 17, 43, 674248661] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime43 | exact ecPrime674248661

private theorem ecPrime64602777703585672770194795749 : Nat.Prime 64602777703585672770194795749 := by
  refine fastPratt 64602777703585672770194795749 2 96 [2, 2, 3, 5383564808632139397516232979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5383564808632139397516232979

public theorem primeLeaf : Nat.Prime 64602777703585672770194795749 := ecPrime64602777703585672770194795749

end TailCertificate.DNew.P1974F1

public theorem TailCertificate.DNew.prime_64602777703585672770194795749 : Nat.Prime 64602777703585672770194795749 := TailCertificate.DNew.P1974F1.primeLeaf

#print axioms TailCertificate.DNew.prime_64602777703585672770194795749


namespace TailCertificate.DNew.P1974F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime19289 : Nat.Prime 19289 := by norm_num

private theorem ecPrime1242211601 : Nat.Prime 1242211601 := by
  refine fastPratt 1242211601 3 31 [2, 2, 2, 2, 5, 5, 7, 23, 19289] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime23 | exact ecPrime19289

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime14563 : Nat.Prime 14563 := by norm_num

private theorem ecPrime81647 : Nat.Prime 81647 := by norm_num

private theorem ecPrime7134151567 : Nat.Prime 7134151567 := by
  refine fastPratt 7134151567 5 33 [2, 3, 14563, 81647] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime14563 | exact ecPrime81647

private theorem ecPrime5093784218839 : Nat.Prime 5093784218839 := by
  refine fastPratt 5093784218839 3 43 [2, 3, 7, 17, 7134151567] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime7134151567

private theorem ecPrime21607931254643662617486413238415389425116780237791042077977967442341 : Nat.Prime 21607931254643662617486413238415389425116780237791042077977967442341 := by
  refine blsCheck 21607931254643662617486413238415389425116780237791042077977967442341 11932843981146666279704070984697358248523257916764410881574304940606 1362070102711898095939707140 1222192614424844167235823361 11647005185738 1222192614424844167235823360 91 [2, 2, 5, 47, 229, 1242211601, 5093784218839] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime47 | exact ecPrime229 | exact ecPrime1242211601 | exact ecPrime5093784218839

public theorem primeLeaf : Nat.Prime 21607931254643662617486413238415389425116780237791042077977967442341 := ecPrime21607931254643662617486413238415389425116780237791042077977967442341

end TailCertificate.DNew.P1974F2

public theorem TailCertificate.DNew.prime_21607931254643662617486413238415389425116780237791042077977967442341 : Nat.Prime 21607931254643662617486413238415389425116780237791042077977967442341 := TailCertificate.DNew.P1974F2.primeLeaf

#print axioms TailCertificate.DNew.prime_21607931254643662617486413238415389425116780237791042077977967442341

