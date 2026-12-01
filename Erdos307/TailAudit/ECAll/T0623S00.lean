module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0623
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2579 : Nat.Prime 2579 := by norm_num

private theorem ecPrime3779 : Nat.Prime 3779 := by norm_num

private theorem ecPrime680759 : Nat.Prime 680759 := by norm_num

private theorem ecPrime793957 : Nat.Prime 793957 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime5921807 : Nat.Prime 5921807 := by
  refine fastPratt 5921807 5 23 [2, 11, 19, 31, 457] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime31 | exact ecPrime457

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime69143 : Nat.Prime 69143 := by norm_num

private theorem ecPrime14658317 : Nat.Prime 14658317 := by
  refine fastPratt 14658317 2 24 [2, 2, 53, 69143] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime69143

private theorem ecPrime31570314470825627670594507114964994712783252342656605310340407978665563562447658418484439821 : Nat.Prime 31570314470825627670594507114964994712783252342656605310340407978665563562447658418484439821 := by
  refine blsCheck 31570314470825627670594507114964994712783252342656605310340407978665563562447658418484439821 15918110260205870134925897859740438496512867498009336998076176046725664592948607367993965998 192046438098306807291589369229114340 142604510072299510678627226607987403 855985473504489707668 142604510072299510678627226607987402 118 [2, 2, 3, 5, 7, 2579, 3779, 680759, 793957, 5921807, 14658317] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime2579 | exact ecPrime3779 | exact ecPrime680759 | exact ecPrime793957 | exact ecPrime5921807 | exact ecPrime14658317

public theorem hybridPrime31570314470825627670594507114964994712783252342656605310340407978665563562447658418484439821 : Nat.Prime 31570314470825627670594507114964994712783252342656605310340407978665563562447658418484439821 := ecPrime31570314470825627670594507114964994712783252342656605310340407978665563562447658418484439821

end TailCertificate.ECAll.T0623
