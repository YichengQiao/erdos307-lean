module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0611F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime50129 : Nat.Prime 50129 := by norm_num

public theorem primeLeaf : Nat.Prime 50129 := ecPrime50129

end TailCertificate.DNew.P0611F0

public theorem TailCertificate.DNew.prime_50129 : Nat.Prime 50129 := TailCertificate.DNew.P0611F0.primeLeaf

#print axioms TailCertificate.DNew.prime_50129


namespace TailCertificate.DNew.P0611F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime298819 : Nat.Prime 298819 := by norm_num

private theorem ecPrime207380387 : Nat.Prime 207380387 := by
  refine fastPratt 207380387 2 28 [2, 347, 298819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime347 | exact ecPrime298819

private theorem ecPrime3732846967 : Nat.Prime 3732846967 := by
  refine fastPratt 3732846967 3 32 [2, 3, 3, 207380387] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime207380387

public theorem primeLeaf : Nat.Prime 3732846967 := ecPrime3732846967

end TailCertificate.DNew.P0611F1

public theorem TailCertificate.DNew.prime_3732846967 : Nat.Prime 3732846967 := TailCertificate.DNew.P0611F1.primeLeaf

#print axioms TailCertificate.DNew.prime_3732846967


namespace TailCertificate.DNew.P0611F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime472052797 : Nat.Prime 472052797 := by
  refine fastPratt 472052797 2 29 [2, 2, 3, 19, 43, 89, 541] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime43 | exact ecPrime89 | exact ecPrime541

private theorem ecPrime2497159296131 : Nat.Prime 2497159296131 := by
  refine fastPratt 2497159296131 2 42 [2, 5, 23, 23, 472052797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime472052797

public theorem primeLeaf : Nat.Prime 2497159296131 := ecPrime2497159296131

end TailCertificate.DNew.P0611F2

public theorem TailCertificate.DNew.prime_2497159296131 : Nat.Prime 2497159296131 := TailCertificate.DNew.P0611F2.primeLeaf

#print axioms TailCertificate.DNew.prime_2497159296131


namespace TailCertificate.DNew.P0611F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime21589 : Nat.Prime 21589 := by norm_num

private theorem ecPrime39709 : Nat.Prime 39709 := by norm_num

private theorem ecPrime39522211961303 : Nat.Prime 39522211961303 := by
  refine fastPratt 39522211961303 5 46 [2, 7, 37, 89, 21589, 39709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime37 | exact ecPrime89 | exact ecPrime21589 | exact ecPrime39709

public theorem primeLeaf : Nat.Prime 39522211961303 := ecPrime39522211961303

end TailCertificate.DNew.P0611F3

public theorem TailCertificate.DNew.prime_39522211961303 : Nat.Prime 39522211961303 := TailCertificate.DNew.P0611F3.primeLeaf

#print axioms TailCertificate.DNew.prime_39522211961303


namespace TailCertificate.DNew.P0611F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime1667 : Nat.Prime 1667 := by norm_num

private theorem ecPrime9769 : Nat.Prime 9769 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime4219 : Nat.Prime 4219 := by norm_num

private theorem ecPrime213383 : Nat.Prime 213383 := by norm_num

private theorem ecPrime5099088935329 : Nat.Prime 5099088935329 := by
  refine fastPratt 5099088935329 19 43 [2, 2, 2, 2, 2, 3, 59, 4219, 213383] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime4219 | exact ecPrime213383

private theorem ecPrime489925797023709993535301 : Nat.Prime 489925797023709993535301 := by
  refine fastPratt 489925797023709993535301 3 79 [2, 2, 5, 5, 59, 1667, 9769, 5099088935329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime59 | exact ecPrime1667 | exact ecPrime9769 | exact ecPrime5099088935329

public theorem primeLeaf : Nat.Prime 489925797023709993535301 := ecPrime489925797023709993535301

end TailCertificate.DNew.P0611F4

public theorem TailCertificate.DNew.prime_489925797023709993535301 : Nat.Prime 489925797023709993535301 := TailCertificate.DNew.P0611F4.primeLeaf

#print axioms TailCertificate.DNew.prime_489925797023709993535301


namespace TailCertificate.DNew.P0611F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime340409 : Nat.Prime 340409 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime70937 : Nat.Prime 70937 := by norm_num

private theorem ecPrime1418741 : Nat.Prime 1418741 := by
  refine fastPratt 1418741 2 21 [2, 2, 5, 70937] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime70937

private theorem ecPrime1430090929 : Nat.Prime 1430090929 := by
  refine fastPratt 1430090929 13 31 [2, 2, 2, 2, 3, 3, 7, 1418741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1418741

private theorem ecPrime947 : Nat.Prime 947 := by norm_num

private theorem ecPrime1699 : Nat.Prime 1699 := by norm_num

private theorem ecPrime3941934851 : Nat.Prime 3941934851 := by
  refine fastPratt 3941934851 7 32 [2, 5, 5, 7, 7, 947, 1699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime947 | exact ecPrime1699

private theorem ecPrime11274650546248133159 : Nat.Prime 11274650546248133159 := by
  refine fastPratt 11274650546248133159 11 64 [2, 1430090929, 3941934851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1430090929 | exact ecPrime3941934851

private theorem ecPrime1559033699527640539519207021615879347328121479 : Nat.Prime 1559033699527640539519207021615879347328121479 := by
  refine partialOrder 1559033699527640539519207021615879347328121479 868851839946665067092317578836533604426559723 23027955106786684563132186 85 [2, 3, 340409, 11274650546248133159] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime340409 | exact ecPrime11274650546248133159

public theorem primeLeaf : Nat.Prime 1559033699527640539519207021615879347328121479 := ecPrime1559033699527640539519207021615879347328121479

end TailCertificate.DNew.P0611F5

public theorem TailCertificate.DNew.prime_1559033699527640539519207021615879347328121479 : Nat.Prime 1559033699527640539519207021615879347328121479 := TailCertificate.DNew.P0611F5.primeLeaf

#print axioms TailCertificate.DNew.prime_1559033699527640539519207021615879347328121479

