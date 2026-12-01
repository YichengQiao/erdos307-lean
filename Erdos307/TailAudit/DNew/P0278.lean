module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0278F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime877 : Nat.Prime 877 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime797 : Nat.Prime 797 := by norm_num

private theorem ecPrime29863 : Nat.Prime 29863 := by norm_num

private theorem ecPrime39443 : Nat.Prime 39443 := by norm_num

private theorem ecPrime2355772619 : Nat.Prime 2355772619 := by
  refine fastPratt 2355772619 2 32 [2, 29863, 39443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29863 | exact ecPrime39443

private theorem ecPrime326693835257683 : Nat.Prime 326693835257683 := by
  refine fastPratt 326693835257683 3 49 [2, 3, 29, 797, 2355772619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime797 | exact ecPrime2355772619

private theorem ecPrime878441173135349180407 : Nat.Prime 878441173135349180407 := by
  refine fastPratt 878441173135349180407 3 70 [2, 3, 7, 73, 877, 326693835257683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime73 | exact ecPrime877 | exact ecPrime326693835257683

private theorem ecPrime26256606665015587002365231 : Nat.Prime 26256606665015587002365231 := by
  refine fastPratt 26256606665015587002365231 7 85 [2, 5, 7, 7, 61, 878441173135349180407] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime61 | exact ecPrime878441173135349180407

public theorem primeLeaf : Nat.Prime 26256606665015587002365231 := ecPrime26256606665015587002365231

end TailCertificate.DNew.P0278F0

public theorem TailCertificate.DNew.prime_26256606665015587002365231 : Nat.Prime 26256606665015587002365231 := TailCertificate.DNew.P0278F0.primeLeaf

#print axioms TailCertificate.DNew.prime_26256606665015587002365231


namespace TailCertificate.DNew.P0278F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime5531 : Nat.Prime 5531 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime314339 : Nat.Prime 314339 := by norm_num

private theorem ecPrime30160198373 : Nat.Prime 30160198373 := by
  refine fastPratt 30160198373 2 35 [2, 2, 17, 17, 83, 314339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime83 | exact ecPrime314339

private theorem ecPrime540531075240907 : Nat.Prime 540531075240907 := by
  refine fastPratt 540531075240907 2 49 [2, 3, 29, 103, 30160198373] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime103 | exact ecPrime30160198373

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime326609 : Nat.Prime 326609 := by norm_num

private theorem ecPrime5878963 : Nat.Prime 5878963 := by
  refine fastPratt 5878963 3 23 [2, 3, 3, 326609] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime326609

private theorem ecPrime178361 : Nat.Prime 178361 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7669 : Nat.Prime 7669 := by norm_num

private theorem ecPrime1334407 : Nat.Prime 1334407 := by
  refine fastPratt 1334407 33 21 [2, 3, 29, 7669] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime7669

private theorem ecPrime1654664681 : Nat.Prime 1654664681 := by
  refine fastPratt 1654664681 3 31 [2, 2, 2, 5, 31, 1334407] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime1334407

private theorem ecPrime3309329363 : Nat.Prime 3309329363 := by
  refine fastPratt 3309329363 2 32 [2, 1654664681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1654664681

private theorem ecPrime21249190602505549 : Nat.Prime 21249190602505549 := by
  refine fastPratt 21249190602505549 2 55 [2, 2, 3, 3, 178361, 3309329363] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime178361 | exact ecPrime3309329363

private theorem ecPrime1757527589686294847426381178248522362347980698959209 : Nat.Prime 1757527589686294847426381178248522362347980698959209 := by
  refine blsCheck 1757527589686294847426381178248522362347980698959209 962927961107470722748777682623494570539352180454722 30980954922355301806690376 25748335510784137627248957 1 25748335510784137627248956 85 [2, 2, 2, 31, 5878963, 21249190602505549] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime5878963 | exact ecPrime21249190602505549

private theorem ecPrime10083281720767602892285658351624572200694646609471152373051010099443683 : Nat.Prime 10083281720767602892285658351624572200694646609471152373051010099443683 := by
  refine fastPratt 10083281720767602892285658351624572200694646609471152373051010099443683 3 233 [2, 3, 29, 61, 540531075240907, 1757527589686294847426381178248522362347980698959209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime61 | exact ecPrime540531075240907 | exact ecPrime1757527589686294847426381178248522362347980698959209

private theorem ecPrime277514660839086483307826314281949491998001441815397080226117401015474501108849 : Nat.Prime 277514660839086483307826314281949491998001441815397080226117401015474501108849 := by
  refine fastPratt 277514660839086483307826314281949491998001441815397080226117401015474501108849 3 258 [2, 2, 2, 2, 311, 5531, 10083281720767602892285658351624572200694646609471152373051010099443683] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime311 | exact ecPrime5531 | exact ecPrime10083281720767602892285658351624572200694646609471152373051010099443683

public theorem primeLeaf : Nat.Prime 277514660839086483307826314281949491998001441815397080226117401015474501108849 := ecPrime277514660839086483307826314281949491998001441815397080226117401015474501108849

end TailCertificate.DNew.P0278F1

public theorem TailCertificate.DNew.prime_277514660839086483307826314281949491998001441815397080226117401015474501108849 : Nat.Prime 277514660839086483307826314281949491998001441815397080226117401015474501108849 := TailCertificate.DNew.P0278F1.primeLeaf

#print axioms TailCertificate.DNew.prime_277514660839086483307826314281949491998001441815397080226117401015474501108849

