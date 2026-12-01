module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2300F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime757 : Nat.Prime 757 := by norm_num

private theorem ecPrime13129409 : Nat.Prime 13129409 := by
  refine fastPratt 13129409 3 24 [2, 2, 2, 2, 2, 2, 271, 757] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime271 | exact ecPrime757

private theorem ecPrime577693997 : Nat.Prime 577693997 := by
  refine fastPratt 577693997 2 30 [2, 2, 11, 13129409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13129409

public theorem primeLeaf : Nat.Prime 577693997 := ecPrime577693997

end TailCertificate.DNew.P2300F0

public theorem TailCertificate.DNew.prime_577693997 : Nat.Prime 577693997 := TailCertificate.DNew.P2300F0.primeLeaf

#print axioms TailCertificate.DNew.prime_577693997


namespace TailCertificate.DNew.P2300F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime419 : Nat.Prime 419 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime6529697 : Nat.Prime 6529697 := by
  refine fastPratt 6529697 3 23 [2, 2, 2, 2, 2, 419, 487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime419 | exact ecPrime487

private theorem ecPrime28835141953 : Nat.Prime 28835141953 := by
  refine fastPratt 28835141953 10 35 [2, 2, 2, 2, 2, 2, 3, 23, 6529697] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime6529697

public theorem primeLeaf : Nat.Prime 28835141953 := ecPrime28835141953

end TailCertificate.DNew.P2300F1

public theorem TailCertificate.DNew.prime_28835141953 : Nat.Prime 28835141953 := TailCertificate.DNew.P2300F1.primeLeaf

#print axioms TailCertificate.DNew.prime_28835141953


namespace TailCertificate.DNew.P2300F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1693 : Nat.Prime 1693 := by norm_num

private theorem ecPrime1153 : Nat.Prime 1153 := by norm_num

private theorem ecPrime2767 : Nat.Prime 2767 := by norm_num

private theorem ecPrime139681 : Nat.Prime 139681 := by norm_num

private theorem ecPrime12477679704869 : Nat.Prime 12477679704869 := by
  refine fastPratt 12477679704869 2 44 [2, 2, 7, 1153, 2767, 139681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1153 | exact ecPrime2767 | exact ecPrime139681

private theorem ecPrime3548951572377660457 : Nat.Prime 3548951572377660457 := by
  refine fastPratt 3548951572377660457 5 62 [2, 2, 2, 3, 7, 1693, 12477679704869] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1693 | exact ecPrime12477679704869

public theorem primeLeaf : Nat.Prime 3548951572377660457 := ecPrime3548951572377660457

end TailCertificate.DNew.P2300F2

public theorem TailCertificate.DNew.prime_3548951572377660457 : Nat.Prime 3548951572377660457 := TailCertificate.DNew.P2300F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3548951572377660457


namespace TailCertificate.DNew.P2300F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime443 : Nat.Prime 443 := by norm_num

private theorem ecPrime4127 : Nat.Prime 4127 := by norm_num

private theorem ecPrime4357 : Nat.Prime 4357 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime4201 : Nat.Prime 4201 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime7457 : Nat.Prime 7457 := by norm_num

private theorem ecPrime11155673 : Nat.Prime 11155673 := by
  refine fastPratt 11155673 3 24 [2, 2, 2, 11, 17, 7457] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime17 | exact ecPrime7457

private theorem ecPrime1124759574553 : Nat.Prime 1124759574553 := by
  refine fastPratt 1124759574553 5 41 [2, 2, 2, 3, 4201, 11155673] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4201 | exact ecPrime11155673

private theorem ecPrime1326011129556455082642389 : Nat.Prime 1326011129556455082642389 := by
  refine fastPratt 1326011129556455082642389 2 81 [2, 2, 37, 443, 4127, 4357, 1124759574553] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime443 | exact ecPrime4127 | exact ecPrime4357 | exact ecPrime1124759574553

public theorem primeLeaf : Nat.Prime 1326011129556455082642389 := ecPrime1326011129556455082642389

end TailCertificate.DNew.P2300F3

public theorem TailCertificate.DNew.prime_1326011129556455082642389 : Nat.Prime 1326011129556455082642389 := TailCertificate.DNew.P2300F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1326011129556455082642389


namespace TailCertificate.DNew.P2300F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime677 : Nat.Prime 677 := by norm_num

private theorem ecPrime10936259 : Nat.Prime 10936259 := by
  refine fastPratt 10936259 2 24 [2, 41, 197, 677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime197 | exact ecPrime677

private theorem ecPrime21872519 : Nat.Prime 21872519 := by
  refine fastPratt 21872519 7 25 [2, 10936259] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime10936259

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime641 : Nat.Prime 641 := by norm_num

private theorem ecPrime1783 : Nat.Prime 1783 := by norm_num

private theorem ecPrime3915469 : Nat.Prime 3915469 := by
  refine fastPratt 3915469 2 22 [2, 2, 3, 3, 61, 1783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime1783

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime316243 : Nat.Prime 316243 := by norm_num

private theorem ecPrime7183143503 : Nat.Prime 7183143503 := by
  refine fastPratt 7183143503 5 33 [2, 41, 277, 316243] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime277 | exact ecPrime316243

private theorem ecPrime172395444073 : Nat.Prime 172395444073 := by
  refine fastPratt 172395444073 5 38 [2, 2, 2, 3, 7183143503] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7183143503

private theorem ecPrime52516799951310903012880296924931507511 : Nat.Prime 52516799951310903012880296924931507511 := by
  refine partialOrder 52516799951310903012880296924931507511 23263470824235713144874424566324049924 333164200525164329026090 79 [2, 5, 7, 11, 641, 3915469, 172395444073] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime641 | exact ecPrime3915469 | exact ecPrime172395444073

private theorem ecPrime403644124425775600556997962165023566729547 : Nat.Prime 403644124425775600556997962165023566729547 := by
  refine fastPratt 403644124425775600556997962165023566729547 2 139 [2, 3, 3, 7, 61, 52516799951310903012880296924931507511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime61 | exact ecPrime52516799951310903012880296924931507511

private theorem ecPrime8846371208302623194745187207436590616937264188130787 : Nat.Prime 8846371208302623194745187207436590616937264188130787 := by
  refine fastPratt 8846371208302623194745187207436590616937264188130787 2 173 [2, 3, 167, 21872519, 403644124425775600556997962165023566729547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime167 | exact ecPrime21872519 | exact ecPrime403644124425775600556997962165023566729547

public theorem primeLeaf : Nat.Prime 8846371208302623194745187207436590616937264188130787 := ecPrime8846371208302623194745187207436590616937264188130787

end TailCertificate.DNew.P2300F4

public theorem TailCertificate.DNew.prime_8846371208302623194745187207436590616937264188130787 : Nat.Prime 8846371208302623194745187207436590616937264188130787 := TailCertificate.DNew.P2300F4.primeLeaf

#print axioms TailCertificate.DNew.prime_8846371208302623194745187207436590616937264188130787

