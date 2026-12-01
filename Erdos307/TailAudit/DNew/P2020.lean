module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2020F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime205537 : Nat.Prime 205537 := by norm_num

private theorem ecPrime632642887 : Nat.Prime 632642887 := by
  refine fastPratt 632642887 5 30 [2, 3, 3, 3, 3, 19, 205537] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime205537

private theorem ecPrime24774295454921 : Nat.Prime 24774295454921 := by
  refine fastPratt 24774295454921 3 45 [2, 2, 2, 5, 11, 89, 632642887] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime89 | exact ecPrime632642887

private theorem ecPrime4013435863697203 : Nat.Prime 4013435863697203 := by
  refine fastPratt 4013435863697203 2 52 [2, 3, 3, 3, 3, 24774295454921] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime24774295454921

public theorem primeLeaf : Nat.Prime 4013435863697203 := ecPrime4013435863697203

end TailCertificate.DNew.P2020F0

public theorem TailCertificate.DNew.prime_4013435863697203 : Nat.Prime 4013435863697203 := TailCertificate.DNew.P2020F0.primeLeaf

#print axioms TailCertificate.DNew.prime_4013435863697203


namespace TailCertificate.DNew.P2020F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime7127 : Nat.Prime 7127 := by norm_num

private theorem ecPrime4960393 : Nat.Prime 4960393 := by
  refine fastPratt 4960393 5 23 [2, 2, 2, 3, 29, 7127] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime7127

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime90599 : Nat.Prime 90599 := by norm_num

private theorem ecPrime10871881 : Nat.Prime 10871881 := by
  refine fastPratt 10871881 7 24 [2, 2, 2, 3, 5, 90599] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime90599

private theorem ecPrime108718811 : Nat.Prime 108718811 := by
  refine fastPratt 108718811 2 27 [2, 5, 10871881] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime10871881

private theorem ecPrime90888925997 : Nat.Prime 90888925997 := by
  refine fastPratt 90888925997 2 37 [2, 2, 11, 19, 108718811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime108718811

private theorem ecPrime94059761202857023128837671 : Nat.Prime 94059761202857023128837671 := by
  refine blsCheck 94059761202857023128837671 82018130581454605914045090 908889259970 784206190801 113 784206190800 40 [2, 5, 90888925997] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime90888925997

private theorem ecPrime767715770937719022777573070703 : Nat.Prime 767715770937719022777573070703 := by
  refine fastPratt 767715770937719022777573070703 5 100 [2, 7, 11, 53, 94059761202857023128837671] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime53 | exact ecPrime94059761202857023128837671

private theorem ecPrime548468154931932919780628083570533632166697 : Nat.Prime 548468154931932919780628083570533632166697 := by
  refine fastPratt 548468154931932919780628083570533632166697 5 139 [2, 2, 2, 3, 17, 353, 4960393, 767715770937719022777573070703] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime353 | exact ecPrime4960393 | exact ecPrime767715770937719022777573070703

private theorem ecPrime3290808929591597518683768501423201793000183 : Nat.Prime 3290808929591597518683768501423201793000183 := by
  refine fastPratt 3290808929591597518683768501423201793000183 3 142 [2, 3, 548468154931932919780628083570533632166697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime548468154931932919780628083570533632166697

public theorem primeLeaf : Nat.Prime 3290808929591597518683768501423201793000183 := ecPrime3290808929591597518683768501423201793000183

end TailCertificate.DNew.P2020F1

public theorem TailCertificate.DNew.prime_3290808929591597518683768501423201793000183 : Nat.Prime 3290808929591597518683768501423201793000183 := TailCertificate.DNew.P2020F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3290808929591597518683768501423201793000183


namespace TailCertificate.DNew.P2020F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime4133 : Nat.Prime 4133 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime5393 : Nat.Prime 5393 := by norm_num

private theorem ecPrime8779 : Nat.Prime 8779 := by norm_num

private theorem ecPrime93459320179 : Nat.Prime 93459320179 := by
  refine fastPratt 93459320179 3 37 [2, 3, 7, 47, 5393, 8779] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime47 | exact ecPrime5393 | exact ecPrime8779

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime10313 : Nat.Prime 10313 := by norm_num

private theorem ecPrime17491 : Nat.Prime 17491 := by norm_num

private theorem ecPrime230719 : Nat.Prime 230719 := by norm_num

private theorem ecPrime48426072349 : Nat.Prime 48426072349 := by
  refine fastPratt 48426072349 2 36 [2, 2, 3, 17491, 230719] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17491 | exact ecPrime230719

private theorem ecPrime193704289397 : Nat.Prime 193704289397 := by
  refine fastPratt 193704289397 2 38 [2, 2, 48426072349] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime48426072349

private theorem ecPrime29947189412087789034456724406166979 : Nat.Prime 29947189412087789034456724406166979 := by
  refine partialOrder 29947189412087789034456724406166979 18638734914853031802766882377416328 443483258714379942 59 [2, 3, 37, 10313, 193704289397] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime10313 | exact ecPrime193704289397

private theorem ecPrime300758174654011710883630294138195746263588270299379 : Nat.Prime 300758174654011710883630294138195746263588270299379 := by
  refine fastPratt 300758174654011710883630294138195746263588270299379 2 168 [2, 13, 4133, 93459320179, 29947189412087789034456724406166979] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime4133 | exact ecPrime93459320179 | exact ecPrime29947189412087789034456724406166979

public theorem primeLeaf : Nat.Prime 300758174654011710883630294138195746263588270299379 := ecPrime300758174654011710883630294138195746263588270299379

end TailCertificate.DNew.P2020F2

public theorem TailCertificate.DNew.prime_300758174654011710883630294138195746263588270299379 : Nat.Prime 300758174654011710883630294138195746263588270299379 := TailCertificate.DNew.P2020F2.primeLeaf

#print axioms TailCertificate.DNew.prime_300758174654011710883630294138195746263588270299379

