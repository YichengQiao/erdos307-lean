module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0671F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime6449 : Nat.Prime 6449 := by norm_num

private theorem ecPrime25037 : Nat.Prime 25037 := by norm_num

private theorem ecPrime100943 : Nat.Prime 100943 := by norm_num

private theorem ecPrime32597242974119 : Nat.Prime 32597242974119 := by
  refine fastPratt 32597242974119 13 45 [2, 6449, 25037, 100943] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime6449 | exact ecPrime25037 | exact ecPrime100943

private theorem ecPrime184109228317824113 : Nat.Prime 184109228317824113 := by
  refine fastPratt 184109228317824113 3 58 [2, 2, 2, 2, 353, 32597242974119] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime353 | exact ecPrime32597242974119

public theorem primeLeaf : Nat.Prime 184109228317824113 := ecPrime184109228317824113

end TailCertificate.DNew.P0671F0

public theorem TailCertificate.DNew.prime_184109228317824113 : Nat.Prime 184109228317824113 := TailCertificate.DNew.P0671F0.primeLeaf

#print axioms TailCertificate.DNew.prime_184109228317824113


namespace TailCertificate.DNew.P0671F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime547 : Nat.Prime 547 := by norm_num

private theorem ecPrime167491 : Nat.Prime 167491 := by norm_num

private theorem ecPrime9363243786762686310328973 : Nat.Prime 9363243786762686310328973 := by
  refine blsCheck 9363243786762686310328973 3398714467850727090239071 597713072348 124574736541 26 124574736540 40 [2, 2, 7, 233, 547, 167491] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime233 | exact ecPrime547 | exact ecPrime167491

public theorem primeLeaf : Nat.Prime 9363243786762686310328973 := ecPrime9363243786762686310328973

end TailCertificate.DNew.P0671F1

public theorem TailCertificate.DNew.prime_9363243786762686310328973 : Nat.Prime 9363243786762686310328973 := TailCertificate.DNew.P0671F1.primeLeaf

#print axioms TailCertificate.DNew.prime_9363243786762686310328973


namespace TailCertificate.DNew.P0671F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime907 : Nat.Prime 907 := by norm_num

private theorem ecPrime4363 : Nat.Prime 4363 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime87083 : Nat.Prime 87083 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime11816201 : Nat.Prime 11816201 := by
  refine fastPratt 11816201 3 24 [2, 2, 2, 5, 5, 11, 41, 131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime41 | exact ecPrime131

private theorem ecPrime30869706950491 : Nat.Prime 30869706950491 := by
  refine fastPratt 30869706950491 3 45 [2, 3, 5, 87083, 11816201] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime87083 | exact ecPrime11816201

private theorem ecPrime827 : Nat.Prime 827 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime601 : Nat.Prime 601 := by norm_num

private theorem ecPrime2539 : Nat.Prime 2539 := by norm_num

private theorem ecPrime4597 : Nat.Prime 4597 := by norm_num

private theorem ecPrime17621030856497 : Nat.Prime 17621030856497 := by
  refine fastPratt 17621030856497 3 45 [2, 2, 2, 2, 157, 601, 2539, 4597] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime157 | exact ecPrime601 | exact ecPrime2539 | exact ecPrime4597

private theorem ecPrime145725925183230191 : Nat.Prime 145725925183230191 := by
  refine fastPratt 145725925183230191 7 58 [2, 5, 827, 17621030856497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime827 | exact ecPrime17621030856497

private theorem ecPrime2487243847942298671328955558543167455849472912565785514785899513 : Nat.Prime 2487243847942298671328955558543167455849472912565785514785899513 := by
  refine partialOrder 2487243847942298671328955558543167455849472912565785514785899513 675282877762763105112529320281993892113907996832171882003560351 5506184325126482795308852011907944 113 [2, 2, 2, 3, 3, 17, 30869706950491, 145725925183230191] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime30869706950491 | exact ecPrime145725925183230191

private theorem ecPrime354334439954701077711424827244017210941516065367810698907407239890050789 : Nat.Prime 354334439954701077711424827244017210941516065367810698907407239890050789 := by
  refine fastPratt 354334439954701077711424827244017210941516065367810698907407239890050789 2 238 [2, 2, 3, 3, 907, 4363, 2487243847942298671328955558543167455849472912565785514785899513] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime907 | exact ecPrime4363 | exact ecPrime2487243847942298671328955558543167455849472912565785514785899513

public theorem primeLeaf : Nat.Prime 354334439954701077711424827244017210941516065367810698907407239890050789 := ecPrime354334439954701077711424827244017210941516065367810698907407239890050789

end TailCertificate.DNew.P0671F2

public theorem TailCertificate.DNew.prime_354334439954701077711424827244017210941516065367810698907407239890050789 : Nat.Prime 354334439954701077711424827244017210941516065367810698907407239890050789 := TailCertificate.DNew.P0671F2.primeLeaf

#print axioms TailCertificate.DNew.prime_354334439954701077711424827244017210941516065367810698907407239890050789

