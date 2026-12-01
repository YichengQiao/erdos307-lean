module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0585
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime1493 : Nat.Prime 1493 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime6451 : Nat.Prime 6451 := by norm_num

private theorem ecPrime13882553 : Nat.Prime 13882553 := by
  refine fastPratt 13882553 3 24 [2, 2, 2, 269, 6451] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime269 | exact ecPrime6451

private theorem ecPrime20929 : Nat.Prime 20929 := by norm_num

private theorem ecPrime1506889 : Nat.Prime 1506889 := by
  refine fastPratt 1506889 7 21 [2, 2, 2, 3, 3, 20929] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime20929

private theorem ecPrime81372007 : Nat.Prime 81372007 := by
  refine fastPratt 81372007 3 27 [2, 3, 3, 3, 1506889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1506889

private theorem ecPrime757 : Nat.Prime 757 := by norm_num

private theorem ecPrime62687 : Nat.Prime 62687 := by norm_num

private theorem ecPrime2562519187 : Nat.Prime 2562519187 := by
  refine fastPratt 2562519187 3 32 [2, 3, 3, 3, 757, 62687] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime757 | exact ecPrime62687

private theorem ecPrime2488222172441105247507614253690136768867595082648855109869466817110441318689441098997409 : Nat.Prime 2488222172441105247507614253690136768867595082648855109869466817110441318689441098997409 := by
  refine blsCheck 2488222172441105247507614253690136768867595082648855109869466817110441318689441098997409 2208476461778891610235881597666622245322937588984327470518948327921115754359351011025998 92121300745893450286624054530135648 43982332058637717199240715390223575 293203420635330877 43982332058637717199240715390223574 117 [2, 2, 2, 2, 2, 3, 3, 7, 97, 109, 1493, 13882553, 81372007, 2562519187] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime97 | exact ecPrime109 | exact ecPrime1493 | exact ecPrime13882553 | exact ecPrime81372007 | exact ecPrime2562519187

public theorem hybridPrime2488222172441105247507614253690136768867595082648855109869466817110441318689441098997409 : Nat.Prime 2488222172441105247507614253690136768867595082648855109869466817110441318689441098997409 := ecPrime2488222172441105247507614253690136768867595082648855109869466817110441318689441098997409

end TailCertificate.ECAll.T0585
