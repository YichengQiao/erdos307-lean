module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1439F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime1873 : Nat.Prime 1873 := by norm_num

private theorem ecPrime2266331 : Nat.Prime 2266331 := by
  refine fastPratt 2266331 2 22 [2, 5, 11, 11, 1873] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime1873

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime21499 : Nat.Prime 21499 := by norm_num

private theorem ecPrime6922679 : Nat.Prime 6922679 := by
  refine fastPratt 6922679 7 23 [2, 7, 23, 21499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23 | exact ecPrime21499

private theorem ecPrime147477370995040601 : Nat.Prime 147477370995040601 := by
  refine fastPratt 147477370995040601 3 58 [2, 2, 2, 5, 5, 47, 2266331, 6922679] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime47 | exact ecPrime2266331 | exact ecPrime6922679

private theorem ecPrime11798189679603248081 : Nat.Prime 11798189679603248081 := by
  refine fastPratt 11798189679603248081 3 64 [2, 2, 2, 2, 5, 147477370995040601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime147477370995040601

public theorem primeLeaf : Nat.Prime 11798189679603248081 := ecPrime11798189679603248081

end TailCertificate.DNew.P1439F0

public theorem TailCertificate.DNew.prime_11798189679603248081 : Nat.Prime 11798189679603248081 := TailCertificate.DNew.P1439F0.primeLeaf

#print axioms TailCertificate.DNew.prime_11798189679603248081


namespace TailCertificate.DNew.P1439F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime5711 : Nat.Prime 5711 := by norm_num

private theorem ecPrime7621 : Nat.Prime 7621 := by norm_num

private theorem ecPrime17669 : Nat.Prime 17669 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime35149 : Nat.Prime 35149 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime12277 : Nat.Prime 12277 := by norm_num

private theorem ecPrime25045081 : Nat.Prime 25045081 := by
  refine fastPratt 25045081 19 25 [2, 2, 2, 3, 5, 17, 12277] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime12277

private theorem ecPrime5704405897407121 : Nat.Prime 5704405897407121 := by
  refine fastPratt 5704405897407121 31 53 [2, 2, 2, 2, 3, 3, 3, 3, 5, 35149, 25045081] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime35149 | exact ecPrime25045081

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime33928079 : Nat.Prime 33928079 := by
  refine fastPratt 33928079 11 26 [2, 47, 61, 61, 97] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime61 | exact ecPrime97

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime719 : Nat.Prime 719 := by norm_num

private theorem ecPrime3529 : Nat.Prime 3529 := by norm_num

private theorem ecPrime158849 : Nat.Prime 158849 := by norm_num

private theorem ecPrime43530314339354652788336023174728484461641218281817 : Nat.Prime 43530314339354652788336023174728484461641218281817 := by
  refine blsCheck 43530314339354652788336023174728484461641218281817 5686815815198763037155783722778451852521694595801 3425550784150389048 515271312811937413 3709633309773 515271312811937412 62 [2, 2, 2, 3, 3, 3, 7, 7, 11, 73, 719, 3529, 158849] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime73 | exact ecPrime719 | exact ecPrime3529 | exact ecPrime158849

private theorem ecPrime2560944502549993250934287269466444641448625144586682316167563 : Nat.Prime 2560944502549993250934287269466444641448625144586682316167563 := by
  refine fastPratt 2560944502549993250934287269466444641448625144586682316167563 2 201 [2, 3, 17, 17, 33928079, 43530314339354652788336023174728484461641218281817] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime33928079 | exact ecPrime43530314339354652788336023174728484461641218281817

private theorem ecPrime3415232411946774129305445522147158459677343270031898618032195504202117066529581359812280689 : Nat.Prime 3415232411946774129305445522147158459677343270031898618032195504202117066529581359812280689 := by
  refine fastPratt 3415232411946774129305445522147158459677343270031898618032195504202117066529581359812280689 3 301 [2, 2, 2, 2, 19, 5711, 7621, 17669, 5704405897407121, 2560944502549993250934287269466444641448625144586682316167563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime5711 | exact ecPrime7621 | exact ecPrime17669 | exact ecPrime5704405897407121 | exact ecPrime2560944502549993250934287269466444641448625144586682316167563

public theorem primeLeaf : Nat.Prime 3415232411946774129305445522147158459677343270031898618032195504202117066529581359812280689 := ecPrime3415232411946774129305445522147158459677343270031898618032195504202117066529581359812280689

end TailCertificate.DNew.P1439F1

public theorem TailCertificate.DNew.prime_3415232411946774129305445522147158459677343270031898618032195504202117066529581359812280689 : Nat.Prime 3415232411946774129305445522147158459677343270031898618032195504202117066529581359812280689 := TailCertificate.DNew.P1439F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3415232411946774129305445522147158459677343270031898618032195504202117066529581359812280689

