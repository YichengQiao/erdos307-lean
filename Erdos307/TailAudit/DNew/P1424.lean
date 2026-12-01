module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1424F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime85333 : Nat.Prime 85333 := by norm_num

private theorem ecPrime26799043602376850999 : Nat.Prime 26799043602376850999 := by
  refine blsCheck 26799043602376850999 22611260188966504001 3242654 694053 2548696 694045 22 [2, 19, 85333] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime85333

public theorem primeLeaf : Nat.Prime 26799043602376850999 := ecPrime26799043602376850999

end TailCertificate.DNew.P1424F0

public theorem TailCertificate.DNew.prime_26799043602376850999 : Nat.Prime 26799043602376850999 := TailCertificate.DNew.P1424F0.primeLeaf

#print axioms TailCertificate.DNew.prime_26799043602376850999


namespace TailCertificate.DNew.P1424F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime4363 : Nat.Prime 4363 := by norm_num

private theorem ecPrime58073 : Nat.Prime 58073 := by norm_num

private theorem ecPrime1030775997124913337503 : Nat.Prime 1030775997124913337503 := by
  refine blsCheck 1030775997124913337503 536955386719251627333 506744998 37411777 4014 37411776 29 [2, 4363, 58073] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4363 | exact ecPrime58073

private theorem ecPrime416433502838464988351213 : Nat.Prime 416433502838464988351213 := by
  refine fastPratt 416433502838464988351213 2 79 [2, 2, 101, 1030775997124913337503] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime1030775997124913337503

public theorem primeLeaf : Nat.Prime 416433502838464988351213 := ecPrime416433502838464988351213

end TailCertificate.DNew.P1424F1

public theorem TailCertificate.DNew.prime_416433502838464988351213 : Nat.Prime 416433502838464988351213 := TailCertificate.DNew.P1424F1.primeLeaf

#print axioms TailCertificate.DNew.prime_416433502838464988351213


namespace TailCertificate.DNew.P1424F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime3313 : Nat.Prime 3313 := by norm_num

private theorem ecPrime106087 : Nat.Prime 106087 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime12858191 : Nat.Prime 12858191 := by
  refine fastPratt 12858191 11 24 [2, 5, 61, 107, 197] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime61 | exact ecPrime107 | exact ecPrime197

private theorem ecPrime89184412777 : Nat.Prime 89184412777 := by
  refine fastPratt 89184412777 5 37 [2, 2, 2, 3, 17, 17, 12858191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime12858191

private theorem ecPrime53755693782813539180259870320970242108568513451132032874090061990345593 : Nat.Prime 53755693782813539180259870320970242108568513451132032874090061990345593 := by
  refine blsCheck 53755693782813539180259870320970242108568513451132032874090061990345593 1146531621779991549474971549960834753759746457680715235762165109963856 453629317965031233423864 414184316299483018290385 261229513147948953484512 414184316299483018290383 79 [2, 2, 2, 3, 3, 3, 67, 3313, 106087, 89184412777] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime67 | exact ecPrime3313 | exact ecPrime106087 | exact ecPrime89184412777

public theorem primeLeaf : Nat.Prime 53755693782813539180259870320970242108568513451132032874090061990345593 := ecPrime53755693782813539180259870320970242108568513451132032874090061990345593

end TailCertificate.DNew.P1424F2

public theorem TailCertificate.DNew.prime_53755693782813539180259870320970242108568513451132032874090061990345593 : Nat.Prime 53755693782813539180259870320970242108568513451132032874090061990345593 := TailCertificate.DNew.P1424F2.primeLeaf

#print axioms TailCertificate.DNew.prime_53755693782813539180259870320970242108568513451132032874090061990345593

