module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0941
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1153 : Nat.Prime 1153 := by norm_num

private theorem ecPrime10163 : Nat.Prime 10163 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime193 : Nat.Prime 193 := by norm_num

private theorem ecPrime3437717 : Nat.Prime 3437717 := by
  refine fastPratt 3437717 2 22 [2, 2, 61, 73, 193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime73 | exact ecPrime193

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime669611 : Nat.Prime 669611 := by norm_num

private theorem ecPrime631061 : Nat.Prime 631061 := by norm_num

private theorem ecPrime5048489 : Nat.Prime 5048489 := by
  refine fastPratt 5048489 3 23 [2, 2, 2, 631061] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime631061

private theorem ecPrime135469 : Nat.Prime 135469 := by norm_num

private theorem ecPrime107291449 : Nat.Prime 107291449 := by
  refine fastPratt 107291449 7 27 [2, 2, 2, 3, 3, 11, 135469] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime135469

private theorem ecPrime2396942697565300843247037609763214117559752598982173810961424684959 : Nat.Prime 2396942697565300843247037609763214117559752598982173810961424684959 := by
  refine blsCheck 2396942697565300843247037609763214117559752598982173810961424684959 2236116189154618957058256534482571341509926432144940225826108738324 47635011670540842024872514 3778414994871419532401035 1056343343084658 3778414994871419532401034 86 [2, 3, 7, 53, 59, 669611, 5048489, 107291449] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime53 | exact ecPrime59 | exact ecPrime669611 | exact ecPrime5048489 | exact ecPrime107291449

private theorem ecPrime101463643836611508557619817211900368936944288925564167538821551864025221879 : Nat.Prime 101463643836611508557619817211900368936944288925564167538821551864025221879 := by
  refine fastPratt 101463643836611508557619817211900368936944288925564167538821551864025221879 7 246 [2, 7, 11, 17, 19, 23, 37, 2396942697565300843247037609763214117559752598982173810961424684959] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime17 | exact ecPrime19 | exact ecPrime23 | exact ecPrime37 | exact ecPrime2396942697565300843247037609763214117559752598982173810961424684959

private theorem ecPrime22323410771140134743307208010639520038451539845908715093699520563797836395661455553 : Nat.Prime 22323410771140134743307208010639520038451539845908715093699520563797836395661455553 := by
  refine fastPratt 22323410771140134743307208010639520038451539845908715093699520563797836395661455553 3 274 [2, 2, 2, 2, 2, 2, 3437717, 101463643836611508557619817211900368936944288925564167538821551864025221879] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3437717 | exact ecPrime101463643836611508557619817211900368936944288925564167538821551864025221879

private theorem ecPrime156950619412897835624312713037391148079911679022256633821810159777497193129804480492759160201 : Nat.Prime 156950619412897835624312713037391148079911679022256633821810159777497193129804480492759160201 := by
  refine fastPratt 156950619412897835624312713037391148079911679022256633821810159777497193129804480492759160201 7 307 [2, 2, 2, 3, 5, 5, 1153, 10163, 22323410771140134743307208010639520038451539845908715093699520563797836395661455553] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1153 | exact ecPrime10163 | exact ecPrime22323410771140134743307208010639520038451539845908715093699520563797836395661455553

public theorem hybridPrime156950619412897835624312713037391148079911679022256633821810159777497193129804480492759160201 : Nat.Prime 156950619412897835624312713037391148079911679022256633821810159777497193129804480492759160201 := ecPrime156950619412897835624312713037391148079911679022256633821810159777497193129804480492759160201

end TailCertificate.ECAll.T0941
