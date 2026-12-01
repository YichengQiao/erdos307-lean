module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3242F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime1787 : Nat.Prime 1787 := by norm_num

private theorem ecPrime38933 : Nat.Prime 38933 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime20389 : Nat.Prime 20389 := by norm_num

private theorem ecPrime3139907 : Nat.Prime 3139907 := by
  refine fastPratt 3139907 2 22 [2, 7, 11, 20389] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime20389

private theorem ecPrime43958699 : Nat.Prime 43958699 := by
  refine fastPratt 43958699 2 26 [2, 7, 3139907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime3139907

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime821 : Nat.Prime 821 := by norm_num

private theorem ecPrime45433 : Nat.Prime 45433 := by norm_num

private theorem ecPrime969812819 : Nat.Prime 969812819 := by
  refine fastPratt 969812819 2 30 [2, 13, 821, 45433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime821 | exact ecPrime45433

private theorem ecPrime426317097967624811 : Nat.Prime 426317097967624811 := by
  refine fastPratt 426317097967624811 2 59 [2, 5, 43958699, 969812819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime43958699 | exact ecPrime969812819

private theorem ecPrime9830019644937492892039 : Nat.Prime 9830019644937492892039 := by
  refine fastPratt 9830019644937492892039 3 74 [2, 3, 3, 3, 7, 61, 426317097967624811] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime61 | exact ecPrime426317097967624811

private theorem ecPrime9259878505531118304300739 : Nat.Prime 9259878505531118304300739 := by
  refine fastPratt 9259878505531118304300739 2 83 [2, 3, 157, 9830019644937492892039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime157 | exact ecPrime9830019644937492892039

private theorem ecPrime165297820134460424418644105267310385483 : Nat.Prime 165297820134460424418644105267310385483 := by
  refine fastPratt 165297820134460424418644105267310385483 2 127 [2, 3, 7, 41, 149, 1787, 38933, 9259878505531118304300739] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime41 | exact ecPrime149 | exact ecPrime1787 | exact ecPrime38933 | exact ecPrime9259878505531118304300739

public theorem primeLeaf : Nat.Prime 165297820134460424418644105267310385483 := ecPrime165297820134460424418644105267310385483

end TailCertificate.DNew.P3242F0

public theorem TailCertificate.DNew.prime_165297820134460424418644105267310385483 : Nat.Prime 165297820134460424418644105267310385483 := TailCertificate.DNew.P3242F0.primeLeaf

#print axioms TailCertificate.DNew.prime_165297820134460424418644105267310385483


namespace TailCertificate.DNew.P3242F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime809 : Nat.Prime 809 := by norm_num

private theorem ecPrime46399 : Nat.Prime 46399 := by norm_num

private theorem ecPrime1948759 : Nat.Prime 1948759 := by
  refine fastPratt 1948759 6 21 [2, 3, 7, 46399] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime46399

private theorem ecPrime136413131 : Nat.Prime 136413131 := by
  refine fastPratt 136413131 2 28 [2, 5, 7, 1948759] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime1948759

private theorem ecPrime5297194702993 : Nat.Prime 5297194702993 := by
  refine fastPratt 5297194702993 5 43 [2, 2, 2, 2, 3, 809, 136413131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime809 | exact ecPrime136413131

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime1151 : Nat.Prime 1151 := by norm_num

private theorem ecPrime571709 : Nat.Prime 571709 := by norm_num

private theorem ecPrime8003927 : Nat.Prime 8003927 := by
  refine fastPratt 8003927 5 23 [2, 7, 571709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime571709

private theorem ecPrime602277706016353 : Nat.Prime 602277706016353 := by
  refine fastPratt 602277706016353 5 50 [2, 2, 2, 2, 2, 3, 3, 227, 1151, 8003927] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime227 | exact ecPrime1151 | exact ecPrime8003927

private theorem ecPrime24378611099194059275518998400260934562640679109413307464625539321 : Nat.Prime 24378611099194059275518998400260934562640679109413307464625539321 := by
  refine blsCheck 24378611099194059275518998400260934562640679109413307464625539321 3761242741612742490113188182676248107337114960097961603470522469 2679921110194104335190277404360 1112207663987906897060055678247 3394 1112207663987906897060055678246 102 [2, 2, 2, 3, 5, 7, 5297194702993, 602277706016353] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime5297194702993 | exact ecPrime602277706016353

public theorem primeLeaf : Nat.Prime 24378611099194059275518998400260934562640679109413307464625539321 := ecPrime24378611099194059275518998400260934562640679109413307464625539321

end TailCertificate.DNew.P3242F1

public theorem TailCertificate.DNew.prime_24378611099194059275518998400260934562640679109413307464625539321 : Nat.Prime 24378611099194059275518998400260934562640679109413307464625539321 := TailCertificate.DNew.P3242F1.primeLeaf

#print axioms TailCertificate.DNew.prime_24378611099194059275518998400260934562640679109413307464625539321

