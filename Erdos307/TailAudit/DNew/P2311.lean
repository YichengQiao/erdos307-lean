module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2311F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime68449 : Nat.Prime 68449 := by norm_num

private theorem ecPrime21888210527 : Nat.Prime 21888210527 := by
  refine fastPratt 21888210527 5 35 [2, 7, 7, 13, 251, 68449] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime251 | exact ecPrime68449

public theorem primeLeaf : Nat.Prime 21888210527 := ecPrime21888210527

end TailCertificate.DNew.P2311F0

public theorem TailCertificate.DNew.prime_21888210527 : Nat.Prime 21888210527 := TailCertificate.DNew.P2311F0.primeLeaf

#print axioms TailCertificate.DNew.prime_21888210527


namespace TailCertificate.DNew.P2311F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime569 : Nat.Prime 569 := by norm_num

private theorem ecPrime40801 : Nat.Prime 40801 := by norm_num

private theorem ecPrime4225269959 : Nat.Prime 4225269959 := by
  refine fastPratt 4225269959 7 32 [2, 7, 13, 569, 40801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime13 | exact ecPrime569 | exact ecPrime40801

private theorem ecPrime94012256587751 : Nat.Prime 94012256587751 := by
  refine fastPratt 94012256587751 13 47 [2, 5, 5, 5, 89, 4225269959] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime89 | exact ecPrime4225269959

private theorem ecPrime248363158314657883018783556830547 : Nat.Prime 248363158314657883018783556830547 := by
  refine blsCheck 248363158314657883018783556830547 187401250895831356643156808327793 2068269644930522 122942148815817 58 122942148815816 51 [2, 11, 94012256587751] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime94012256587751

public theorem primeLeaf : Nat.Prime 248363158314657883018783556830547 := ecPrime248363158314657883018783556830547

end TailCertificate.DNew.P2311F1

public theorem TailCertificate.DNew.prime_248363158314657883018783556830547 : Nat.Prime 248363158314657883018783556830547 := TailCertificate.DNew.P2311F1.primeLeaf

#print axioms TailCertificate.DNew.prime_248363158314657883018783556830547


namespace TailCertificate.DNew.P2311F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime3413 : Nat.Prime 3413 := by norm_num

private theorem ecPrime4349 : Nat.Prime 4349 := by norm_num

private theorem ecPrime1101895118333 : Nat.Prime 1101895118333 := by
  refine fastPratt 1101895118333 2 41 [2, 2, 67, 277, 3413, 4349] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime277 | exact ecPrime3413 | exact ecPrime4349

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime557 : Nat.Prime 557 := by norm_num

private theorem ecPrime415379 : Nat.Prime 415379 := by norm_num

private theorem ecPrime92354534040106867009627 : Nat.Prime 92354534040106867009627 := by
  refine partialOrder 92354534040106867009627 26358610611616829490957 6400974605598 43 [2, 3, 3, 29, 53, 557, 415379] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime53 | exact ecPrime557 | exact ecPrime415379

private theorem ecPrime376528266785796084816306164731715996435464110446128965336856573601 : Nat.Prime 376528266785796084816306164731715996435464110446128965336856573601 := by
  refine partialOrder 376528266785796084816306164731715996435464110446128965336856573601 50745838797806379414255944807324940338406837148506847482673966895 895532089889471168565541765733687760800 130 [2, 2, 2, 2, 2, 5, 5, 11, 1101895118333, 92354534040106867009627] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime1101895118333 | exact ecPrime92354534040106867009627

private theorem ecPrime9789734936430698205223960283024615907322066871599353098758270913627 : Nat.Prime 9789734936430698205223960283024615907322066871599353098758270913627 := by
  refine fastPratt 9789734936430698205223960283024615907322066871599353098758270913627 2 223 [2, 13, 376528266785796084816306164731715996435464110446128965336856573601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime376528266785796084816306164731715996435464110446128965336856573601

public theorem primeLeaf : Nat.Prime 9789734936430698205223960283024615907322066871599353098758270913627 := ecPrime9789734936430698205223960283024615907322066871599353098758270913627

end TailCertificate.DNew.P2311F2

public theorem TailCertificate.DNew.prime_9789734936430698205223960283024615907322066871599353098758270913627 : Nat.Prime 9789734936430698205223960283024615907322066871599353098758270913627 := TailCertificate.DNew.P2311F2.primeLeaf

#print axioms TailCertificate.DNew.prime_9789734936430698205223960283024615907322066871599353098758270913627

