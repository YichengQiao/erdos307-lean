module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2024F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime36761 : Nat.Prime 36761 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime1243793 : Nat.Prime 1243793 := by
  refine fastPratt 1243793 3 21 [2, 2, 2, 2, 11, 37, 191] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime37 | exact ecPrime191

private theorem ecPrime2487587 : Nat.Prime 2487587 := by
  refine fastPratt 2487587 2 22 [2, 1243793] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1243793

private theorem ecPrime548677114243 : Nat.Prime 548677114243 := by
  refine fastPratt 548677114243 2 39 [2, 3, 36761, 2487587] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime36761 | exact ecPrime2487587

public theorem primeLeaf : Nat.Prime 548677114243 := ecPrime548677114243

end TailCertificate.DNew.P2024F0

public theorem TailCertificate.DNew.prime_548677114243 : Nat.Prime 548677114243 := TailCertificate.DNew.P2024F0.primeLeaf

#print axioms TailCertificate.DNew.prime_548677114243


namespace TailCertificate.DNew.P2024F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime330721 : Nat.Prime 330721 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime2467 : Nat.Prime 2467 := by norm_num

private theorem ecPrime4357 : Nat.Prime 4357 := by norm_num

private theorem ecPrime17971858169 : Nat.Prime 17971858169 := by
  refine fastPratt 17971858169 3 35 [2, 2, 2, 11, 19, 2467, 4357] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime19 | exact ecPrime2467 | exact ecPrime4357

private theorem ecPrime35943716339 : Nat.Prime 35943716339 := by
  refine fastPratt 35943716339 2 36 [2, 17971858169] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17971858169

private theorem ecPrime23774683622700839 : Nat.Prime 23774683622700839 := by
  refine fastPratt 23774683622700839 11 55 [2, 330721, 35943716339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime330721 | exact ecPrime35943716339

public theorem primeLeaf : Nat.Prime 23774683622700839 := ecPrime23774683622700839

end TailCertificate.DNew.P2024F1

public theorem TailCertificate.DNew.prime_23774683622700839 : Nat.Prime 23774683622700839 := TailCertificate.DNew.P2024F1.primeLeaf

#print axioms TailCertificate.DNew.prime_23774683622700839


namespace TailCertificate.DNew.P2024F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime857 : Nat.Prime 857 := by norm_num

private theorem ecPrime1086677 : Nat.Prime 1086677 := by
  refine fastPratt 1086677 2 21 [2, 2, 317, 857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime317 | exact ecPrime857

private theorem ecPrime188171 : Nat.Prime 188171 := by norm_num

private theorem ecPrime1505369 : Nat.Prime 1505369 := by
  refine fastPratt 1505369 3 21 [2, 2, 2, 188171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime188171

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime917669 : Nat.Prime 917669 := by norm_num

private theorem ecPrime16518043 : Nat.Prime 16518043 := by
  refine fastPratt 16518043 2 24 [2, 3, 3, 917669] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime917669

private theorem ecPrime734263 : Nat.Prime 734263 := by norm_num

private theorem ecPrime39650203 : Nat.Prime 39650203 := by
  refine fastPratt 39650203 2 26 [2, 3, 3, 3, 734263] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime734263

private theorem ecPrime51085613132792863 : Nat.Prime 51085613132792863 := by
  refine fastPratt 51085613132792863 5 56 [2, 3, 13, 16518043, 39650203] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime16518043 | exact ecPrime39650203

private theorem ecPrime17650842189637740182266546950624473079374375963440930872996184103228724511618043 : Nat.Prime 17650842189637740182266546950624473079374375963440930872996184103228724511618043 := by
  refine blsCheck 17650842189637740182266546950624473079374375963440930872996184103228724511618043 5530391654573164724119359166826484072272021987745059626932238897440008388898732 167136787083021749773705363238 20130514906277910040014602443 631860684148040739782 20130514906277910040014602442 98 [2, 1086677, 1505369, 51085613132792863] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1086677 | exact ecPrime1505369 | exact ecPrime51085613132792863

public theorem primeLeaf : Nat.Prime 17650842189637740182266546950624473079374375963440930872996184103228724511618043 := ecPrime17650842189637740182266546950624473079374375963440930872996184103228724511618043

end TailCertificate.DNew.P2024F2

public theorem TailCertificate.DNew.prime_17650842189637740182266546950624473079374375963440930872996184103228724511618043 : Nat.Prime 17650842189637740182266546950624473079374375963440930872996184103228724511618043 := TailCertificate.DNew.P2024F2.primeLeaf

#print axioms TailCertificate.DNew.prime_17650842189637740182266546950624473079374375963440930872996184103228724511618043

