module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0423F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime967 : Nat.Prime 967 := by norm_num

private theorem ecPrime13171 : Nat.Prime 13171 := by norm_num

private theorem ecPrime173 : Nat.Prime 173 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime121867 : Nat.Prime 121867 := by norm_num

private theorem ecPrime27785677 : Nat.Prime 27785677 := by
  refine fastPratt 27785677 2 25 [2, 2, 3, 19, 121867] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime121867

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime7621 : Nat.Prime 7621 := by norm_num

private theorem ecPrime10456013 : Nat.Prime 10456013 := by
  refine fastPratt 10456013 2 24 [2, 2, 7, 7, 7, 7621] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime7621

private theorem ecPrime627360781 : Nat.Prime 627360781 := by
  refine fastPratt 627360781 2 30 [2, 2, 3, 5, 10456013] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime10456013

private theorem ecPrime2371371044024967686283139504336883696472077 : Nat.Prime 2371371044024967686283139504336883696472077 := by
  refine blsCheck 2371371044024967686283139504336883696472077 2066376082335872472391455413771578549102361 12062697664146946004 1340378693377847331 16297 1340378693377847330 64 [2, 2, 173, 27785677, 627360781] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime173 | exact ecPrime27785677 | exact ecPrime627360781

private theorem ecPrime1462411257258295033820077003265180544826718799312937381 : Nat.Prime 1462411257258295033820077003265180544826718799312937381 := by
  refine fastPratt 1462411257258295033820077003265180544826718799312937381 2 180 [2, 2, 3, 3, 5, 269, 967, 13171, 2371371044024967686283139504336883696472077] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime269 | exact ecPrime967 | exact ecPrime13171 | exact ecPrime2371371044024967686283139504336883696472077

public theorem primeLeaf : Nat.Prime 1462411257258295033820077003265180544826718799312937381 := ecPrime1462411257258295033820077003265180544826718799312937381

end TailCertificate.DNew.P0423F0

public theorem TailCertificate.DNew.prime_1462411257258295033820077003265180544826718799312937381 : Nat.Prime 1462411257258295033820077003265180544826718799312937381 := TailCertificate.DNew.P0423F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1462411257258295033820077003265180544826718799312937381


namespace TailCertificate.DNew.P0423F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime123127 : Nat.Prime 123127 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1453 : Nat.Prime 1453 := by norm_num

private theorem ecPrime1822063 : Nat.Prime 1822063 := by
  refine fastPratt 1822063 6 21 [2, 3, 11, 19, 1453] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime19 | exact ecPrime1453

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime4231 : Nat.Prime 4231 := by norm_num

private theorem ecPrime27416881 : Nat.Prime 27416881 := by
  refine fastPratt 27416881 13 25 [2, 2, 2, 2, 3, 3, 3, 3, 5, 4231] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime4231

private theorem ecPrime1423 : Nat.Prime 1423 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime8089 : Nat.Prime 8089 := by norm_num

private theorem ecPrime2653193 : Nat.Prime 2653193 := by
  refine fastPratt 2653193 3 22 [2, 2, 2, 41, 8089] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime8089

private theorem ecPrime5306387 : Nat.Prime 5306387 := by
  refine fastPratt 5306387 2 23 [2, 2653193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2653193

private theorem ecPrime15101977403 : Nat.Prime 15101977403 := by
  refine fastPratt 15101977403 2 34 [2, 1423, 5306387] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1423 | exact ecPrime5306387

private theorem ecPrime93220257242171168096356986790006196600021 : Nat.Prime 93220257242171168096356986790006196600021 := by
  refine partialOrder 93220257242171168096356986790006196600021 59220231834630556454832569961609406221330 3535979461936199967220 72 [2, 2, 5, 7, 61, 27416881, 15101977403] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime61 | exact ecPrime27416881 | exact ecPrime15101977403

private theorem ecPrime69767478324989440317636981763136088986401899893356126057 : Nat.Prime 69767478324989440317636981763136088986401899893356126057 := by
  refine fastPratt 69767478324989440317636981763136088986401899893356126057 10 186 [2, 2, 2, 3, 139, 123127, 1822063, 93220257242171168096356986790006196600021] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime139 | exact ecPrime123127 | exact ecPrime1822063 | exact ecPrime93220257242171168096356986790006196600021

public theorem primeLeaf : Nat.Prime 69767478324989440317636981763136088986401899893356126057 := ecPrime69767478324989440317636981763136088986401899893356126057

end TailCertificate.DNew.P0423F1

public theorem TailCertificate.DNew.prime_69767478324989440317636981763136088986401899893356126057 : Nat.Prime 69767478324989440317636981763136088986401899893356126057 := TailCertificate.DNew.P0423F1.primeLeaf

#print axioms TailCertificate.DNew.prime_69767478324989440317636981763136088986401899893356126057

