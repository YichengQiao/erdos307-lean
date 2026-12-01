module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2883F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime1091 : Nat.Prime 1091 := by norm_num

private theorem ecPrime1501217 : Nat.Prime 1501217 := by
  refine fastPratt 1501217 3 21 [2, 2, 2, 2, 2, 43, 1091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime1091

public theorem primeLeaf : Nat.Prime 1501217 := ecPrime1501217

end TailCertificate.DNew.P2883F0

public theorem TailCertificate.DNew.prime_1501217 : Nat.Prime 1501217 := TailCertificate.DNew.P2883F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1501217


namespace TailCertificate.DNew.P2883F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime1922233 : Nat.Prime 1922233 := by
  refine fastPratt 1922233 7 21 [2, 2, 2, 3, 13, 61, 101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime61 | exact ecPrime101

public theorem primeLeaf : Nat.Prime 1922233 := ecPrime1922233

end TailCertificate.DNew.P2883F1

public theorem TailCertificate.DNew.prime_1922233 : Nat.Prime 1922233 := TailCertificate.DNew.P2883F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1922233


namespace TailCertificate.DNew.P2883F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime931921 : Nat.Prime 931921 := by norm_num

private theorem ecPrime67098313 : Nat.Prime 67098313 := by
  refine fastPratt 67098313 5 26 [2, 2, 2, 3, 3, 931921] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime931921

private theorem ecPrime11675106463 : Nat.Prime 11675106463 := by
  refine fastPratt 11675106463 3 34 [2, 3, 29, 67098313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime67098313

public theorem primeLeaf : Nat.Prime 11675106463 := ecPrime11675106463

end TailCertificate.DNew.P2883F2

public theorem TailCertificate.DNew.prime_11675106463 : Nat.Prime 11675106463 := TailCertificate.DNew.P2883F2.primeLeaf

#print axioms TailCertificate.DNew.prime_11675106463


namespace TailCertificate.DNew.P2883F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime2053 : Nat.Prime 2053 := by norm_num

private theorem ecPrime603613 : Nat.Prime 603613 := by norm_num

private theorem ecPrime139187 : Nat.Prime 139187 := by norm_num

private theorem ecPrime6680977 : Nat.Prime 6680977 := by
  refine fastPratt 6680977 5 23 [2, 2, 2, 2, 3, 139187] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime139187

private theorem ecPrime40327245699011 : Nat.Prime 40327245699011 := by
  refine fastPratt 40327245699011 2 46 [2, 5, 603613, 6680977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime603613 | exact ecPrime6680977

private theorem ecPrime483926948388133 : Nat.Prime 483926948388133 := by
  refine fastPratt 483926948388133 2 49 [2, 2, 3, 40327245699011] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime40327245699011

private theorem ecPrime983567004790428678511 : Nat.Prime 983567004790428678511 := by
  refine fastPratt 983567004790428678511 6 70 [2, 3, 3, 5, 11, 2053, 483926948388133] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime2053 | exact ecPrime483926948388133

private theorem ecPrime5901402028742572071067 : Nat.Prime 5901402028742572071067 := by
  refine fastPratt 5901402028742572071067 2 73 [2, 3, 983567004790428678511] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime983567004790428678511

public theorem primeLeaf : Nat.Prime 5901402028742572071067 := ecPrime5901402028742572071067

end TailCertificate.DNew.P2883F3

public theorem TailCertificate.DNew.prime_5901402028742572071067 : Nat.Prime 5901402028742572071067 := TailCertificate.DNew.P2883F3.primeLeaf

#print axioms TailCertificate.DNew.prime_5901402028742572071067


namespace TailCertificate.DNew.P2883F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime938117 : Nat.Prime 938117 := by norm_num

private theorem ecPrime279709 : Nat.Prime 279709 := by norm_num

private theorem ecPrime1118837 : Nat.Prime 1118837 := by
  refine fastPratt 1118837 2 21 [2, 2, 279709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime279709

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime83497 : Nat.Prime 83497 := by norm_num

private theorem ecPrime328644193 : Nat.Prime 328644193 := by
  refine fastPratt 328644193 5 29 [2, 2, 2, 2, 2, 3, 41, 83497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime41 | exact ecPrime83497

private theorem ecPrime735398565927083 : Nat.Prime 735398565927083 := by
  refine fastPratt 735398565927083 2 50 [2, 1118837, 328644193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1118837 | exact ecPrime328644193

private theorem ecPrime49140851555489450540677382589500059616391379010658027589426622137 : Nat.Prime 49140851555489450540677382589500059616391379010658027589426622137 := by
  refine blsCheck 49140851555489450540677382589500059616391379010658027589426622137 5846647009898751442963503326255002158952736817521143898845961589 49672072545970847235192 13719960889246045100369 19916733663048287667 13719960889246045100368 76 [2, 2, 2, 3, 3, 938117, 735398565927083] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime938117 | exact ecPrime735398565927083

public theorem primeLeaf : Nat.Prime 49140851555489450540677382589500059616391379010658027589426622137 := ecPrime49140851555489450540677382589500059616391379010658027589426622137

end TailCertificate.DNew.P2883F4

public theorem TailCertificate.DNew.prime_49140851555489450540677382589500059616391379010658027589426622137 : Nat.Prime 49140851555489450540677382589500059616391379010658027589426622137 := TailCertificate.DNew.P2883F4.primeLeaf

#print axioms TailCertificate.DNew.prime_49140851555489450540677382589500059616391379010658027589426622137

