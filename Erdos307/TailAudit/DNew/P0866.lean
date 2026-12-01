module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0866F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime24551 : Nat.Prime 24551 := by norm_num

public theorem primeLeaf : Nat.Prime 24551 := ecPrime24551

end TailCertificate.DNew.P0866F0

public theorem TailCertificate.DNew.prime_24551 : Nat.Prime 24551 := TailCertificate.DNew.P0866F0.primeLeaf

#print axioms TailCertificate.DNew.prime_24551


namespace TailCertificate.DNew.P0866F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime7927 : Nat.Prime 7927 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2671 : Nat.Prime 2671 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime12071 : Nat.Prime 12071 := by norm_num

private theorem ecPrime16006147 : Nat.Prime 16006147 := by
  refine fastPratt 16006147 2 24 [2, 3, 13, 17, 12071] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime17 | exact ecPrime12071

private theorem ecPrime35912031655081 : Nat.Prime 35912031655081 := by
  refine fastPratt 35912031655081 11 46 [2, 2, 2, 3, 5, 7, 2671, 16006147] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime2671 | exact ecPrime16006147

private theorem ecPrime581769200333635315959515406812648401017721842872897 : Nat.Prime 581769200333635315959515406812648401017721842872897 := by
  refine blsCheck 581769200333635315959515406812648401017721842872897 213802967955433908891954271264177958771185930498420 19694932710345157187008 18064570875851582640863 1499828 18064570875851582640862 75 [2, 2, 2, 2, 2, 2, 23, 47, 7927, 35912031655081] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime47 | exact ecPrime7927 | exact ecPrime35912031655081

public theorem primeLeaf : Nat.Prime 581769200333635315959515406812648401017721842872897 := ecPrime581769200333635315959515406812648401017721842872897

end TailCertificate.DNew.P0866F1

public theorem TailCertificate.DNew.prime_581769200333635315959515406812648401017721842872897 : Nat.Prime 581769200333635315959515406812648401017721842872897 := TailCertificate.DNew.P0866F1.primeLeaf

#print axioms TailCertificate.DNew.prime_581769200333635315959515406812648401017721842872897


namespace TailCertificate.DNew.P0866F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime2273 : Nat.Prime 2273 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime5209 : Nat.Prime 5209 := by norm_num

private theorem ecPrime1101599321 : Nat.Prime 1101599321 := by
  refine fastPratt 1101599321 3 31 [2, 2, 2, 5, 17, 311, 5209] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime311 | exact ecPrime5209

private theorem ecPrime19828787779 : Nat.Prime 19828787779 := by
  refine fastPratt 19828787779 2 35 [2, 3, 3, 1101599321] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1101599321

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime563 : Nat.Prime 563 := by norm_num

private theorem ecPrime8537 : Nat.Prime 8537 := by norm_num

private theorem ecPrime36528115601 : Nat.Prime 36528115601 := by
  refine fastPratt 36528115601 3 36 [2, 2, 2, 2, 5, 5, 19, 563, 8537] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime563 | exact ecPrime8537

private theorem ecPrime219168693607 : Nat.Prime 219168693607 := by
  refine fastPratt 219168693607 5 38 [2, 3, 36528115601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime36528115601

private theorem ecPrime94242538251011 : Nat.Prime 94242538251011 := by
  refine fastPratt 94242538251011 10 47 [2, 5, 43, 219168693607] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime43 | exact ecPrime219168693607

private theorem ecPrime285956197678183125224525077736337954128429616716178283 : Nat.Prime 285956197678183125224525077736337954128429616716178283 := by
  refine partialOrder 285956197678183125224525077736337954128429616716178283 232591565971730743528333928270672267858117820447031286 25485539135024658840391532022 95 [2, 3, 2273, 19828787779, 94242538251011] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2273 | exact ecPrime19828787779 | exact ecPrime94242538251011

public theorem primeLeaf : Nat.Prime 285956197678183125224525077736337954128429616716178283 := ecPrime285956197678183125224525077736337954128429616716178283

end TailCertificate.DNew.P0866F2

public theorem TailCertificate.DNew.prime_285956197678183125224525077736337954128429616716178283 : Nat.Prime 285956197678183125224525077736337954128429616716178283 := TailCertificate.DNew.P0866F2.primeLeaf

#print axioms TailCertificate.DNew.prime_285956197678183125224525077736337954128429616716178283

