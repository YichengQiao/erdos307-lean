module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1295F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime383 : Nat.Prime 383 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime9777301 : Nat.Prime 9777301 := by
  refine fastPratt 9777301 2 24 [2, 2, 3, 5, 5, 13, 23, 109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime23 | exact ecPrime109

private theorem ecPrime34742186587663441 : Nat.Prime 34742186587663441 := by
  refine fastPratt 34742186587663441 7 55 [2, 2, 2, 2, 3, 5, 29, 31, 43, 383, 9777301] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime29 | exact ecPrime31 | exact ecPrime43 | exact ecPrime383 | exact ecPrime9777301

public theorem primeLeaf : Nat.Prime 34742186587663441 := ecPrime34742186587663441

end TailCertificate.DNew.P1295F0

public theorem TailCertificate.DNew.prime_34742186587663441 : Nat.Prime 34742186587663441 := TailCertificate.DNew.P1295F0.primeLeaf

#print axioms TailCertificate.DNew.prime_34742186587663441


namespace TailCertificate.DNew.P1295F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime192917 : Nat.Prime 192917 := by norm_num

private theorem ecPrime1037666129442211156205314038307751 : Nat.Prime 1037666129442211156205314038307751 := by
  refine blsCheck 1037666129442211156205314038307751 366466168571668230145269231019969 11968522450750 8061547356877 7243968 8061547356876 44 [2, 5, 5, 5, 19, 37, 353, 192917] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime37 | exact ecPrime353 | exact ecPrime192917

public theorem primeLeaf : Nat.Prime 1037666129442211156205314038307751 := ecPrime1037666129442211156205314038307751

end TailCertificate.DNew.P1295F1

public theorem TailCertificate.DNew.prime_1037666129442211156205314038307751 : Nat.Prime 1037666129442211156205314038307751 := TailCertificate.DNew.P1295F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1037666129442211156205314038307751


namespace TailCertificate.DNew.P1295F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime47111 : Nat.Prime 47111 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime8009 : Nat.Prime 8009 := by norm_num

private theorem ecPrime5382049 : Nat.Prime 5382049 := by
  refine fastPratt 5382049 11 23 [2, 2, 2, 2, 2, 3, 7, 8009] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime8009

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime577 : Nat.Prime 577 := by norm_num

private theorem ecPrime853 : Nat.Prime 853 := by norm_num

private theorem ecPrime28387 : Nat.Prime 28387 := by norm_num

private theorem ecPrime2865339729166949 : Nat.Prime 2865339729166949 := by
  refine fastPratt 2865339729166949 2 52 [2, 2, 11, 59, 79, 577, 853, 28387] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime59 | exact ecPrime79 | exact ecPrime577 | exact ecPrime853 | exact ecPrime28387

private theorem ecPrime108882909708344063 : Nat.Prime 108882909708344063 := by
  refine fastPratt 108882909708344063 5 57 [2, 19, 2865339729166949] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime2865339729166949

private theorem ecPrime18555171778257004256232788375967618806242953949566928953825062189 : Nat.Prime 18555171778257004256232788375967618806242953949566928953825062189 := by
  refine blsCheck 18555171778257004256232788375967618806242953949566928953825062189 8682646769887259535513927215921357910721090591370281594924438812 110430663039781009968347094628 95839127067116765873674419255 1521547 95839127067116765873674419254 97 [2, 2, 47111, 5382049, 108882909708344063] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47111 | exact ecPrime5382049 | exact ecPrime108882909708344063

public theorem primeLeaf : Nat.Prime 18555171778257004256232788375967618806242953949566928953825062189 := ecPrime18555171778257004256232788375967618806242953949566928953825062189

end TailCertificate.DNew.P1295F2

public theorem TailCertificate.DNew.prime_18555171778257004256232788375967618806242953949566928953825062189 : Nat.Prime 18555171778257004256232788375967618806242953949566928953825062189 := TailCertificate.DNew.P1295F2.primeLeaf

#print axioms TailCertificate.DNew.prime_18555171778257004256232788375967618806242953949566928953825062189

