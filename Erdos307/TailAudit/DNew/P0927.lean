module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0927F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime221567 : Nat.Prime 221567 := by norm_num

public theorem primeLeaf : Nat.Prime 221567 := ecPrime221567

end TailCertificate.DNew.P0927F0

public theorem TailCertificate.DNew.prime_221567 : Nat.Prime 221567 := TailCertificate.DNew.P0927F0.primeLeaf

#print axioms TailCertificate.DNew.prime_221567


namespace TailCertificate.DNew.P0927F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime686801 : Nat.Prime 686801 := by norm_num

private theorem ecPrime28845643 : Nat.Prime 28845643 := by
  refine fastPratt 28845643 5 25 [2, 3, 7, 686801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime686801

private theorem ecPrime4042146309055735407103 : Nat.Prime 4042146309055735407103 := by
  refine blsCheck 4042146309055735407103 3975813251879594796255 519221574 323181391 14993 323181390 29 [2, 3, 3, 28845643] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime28845643

public theorem primeLeaf : Nat.Prime 4042146309055735407103 := ecPrime4042146309055735407103

end TailCertificate.DNew.P0927F1

public theorem TailCertificate.DNew.prime_4042146309055735407103 : Nat.Prime 4042146309055735407103 := TailCertificate.DNew.P0927F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4042146309055735407103


namespace TailCertificate.DNew.P0927F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime3115253 : Nat.Prime 3115253 := by
  refine fastPratt 3115253 3 22 [2, 2, 7, 31, 37, 97] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime31 | exact ecPrime37 | exact ecPrime97

private theorem ecPrime6230507 : Nat.Prime 6230507 := by
  refine fastPratt 6230507 2 23 [2, 3115253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3115253

private theorem ecPrime37383043 : Nat.Prime 37383043 := by
  refine fastPratt 37383043 2 26 [2, 3, 6230507] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime6230507

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime8387 : Nat.Prime 8387 := by norm_num

private theorem ecPrime54213569 : Nat.Prime 54213569 := by
  refine fastPratt 54213569 3 26 [2, 2, 2, 2, 2, 2, 101, 8387] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime8387

private theorem ecPrime599893781608698233 : Nat.Prime 599893781608698233 := by
  refine fastPratt 599893781608698233 3 60 [2, 2, 2, 37, 37383043, 54213569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime37383043 | exact ecPrime54213569

private theorem ecPrime88979840852688175661306692625691544091 : Nat.Prime 88979840852688175661306692625691544091 := by
  refine blsCheck 88979840852688175661306692625691544091 51798764673465022828731760862430933200 5998937816086982330 2834723668001545213 2 2834723668001545212 63 [2, 5, 599893781608698233] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime599893781608698233

public theorem primeLeaf : Nat.Prime 88979840852688175661306692625691544091 := ecPrime88979840852688175661306692625691544091

end TailCertificate.DNew.P0927F2

public theorem TailCertificate.DNew.prime_88979840852688175661306692625691544091 : Nat.Prime 88979840852688175661306692625691544091 := TailCertificate.DNew.P0927F2.primeLeaf

#print axioms TailCertificate.DNew.prime_88979840852688175661306692625691544091


namespace TailCertificate.DNew.P0927F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime5147 : Nat.Prime 5147 := by norm_num

private theorem ecPrime475109 : Nat.Prime 475109 := by norm_num

private theorem ecPrime112487757059 : Nat.Prime 112487757059 := by
  refine fastPratt 112487757059 2 37 [2, 23, 5147, 475109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime5147 | exact ecPrime475109

private theorem ecPrime11287 : Nat.Prime 11287 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime349 : Nat.Prime 349 := by norm_num

private theorem ecPrime3270829 : Nat.Prime 3270829 := by
  refine fastPratt 3270829 2 22 [2, 2, 3, 11, 71, 349] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime71 | exact ecPrime349

private theorem ecPrime798082277 : Nat.Prime 798082277 := by
  refine fastPratt 798082277 2 30 [2, 2, 61, 3270829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime3270829

private theorem ecPrime18015909320999 : Nat.Prime 18015909320999 := by
  refine fastPratt 18015909320999 7 45 [2, 11287, 798082277] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11287 | exact ecPrime798082277

private theorem ecPrime7040627115474908448407489742841847546152645312331 : Nat.Prime 7040627115474908448407489742841847546152645312331 := by
  refine partialOrder 7040627115474908448407489742841847546152645312331 230362932518161703306982069679530370285167501644 13963062000883838106763573490 94 [2, 5, 13, 53, 112487757059, 18015909320999] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime53 | exact ecPrime112487757059 | exact ecPrime18015909320999

public theorem primeLeaf : Nat.Prime 7040627115474908448407489742841847546152645312331 := ecPrime7040627115474908448407489742841847546152645312331

end TailCertificate.DNew.P0927F3

public theorem TailCertificate.DNew.prime_7040627115474908448407489742841847546152645312331 : Nat.Prime 7040627115474908448407489742841847546152645312331 := TailCertificate.DNew.P0927F3.primeLeaf

#print axioms TailCertificate.DNew.prime_7040627115474908448407489742841847546152645312331

