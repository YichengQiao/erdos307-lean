module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1091F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1223 : Nat.Prime 1223 := by norm_num

private theorem ecPrime35381 : Nat.Prime 35381 := by norm_num

private theorem ecPrime75629 : Nat.Prime 75629 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime1733 : Nat.Prime 1733 := by norm_num

private theorem ecPrime9277 : Nat.Prime 9277 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3469 : Nat.Prime 3469 := by norm_num

private theorem ecPrime3613 : Nat.Prime 3613 := by norm_num

private theorem ecPrime125334971 : Nat.Prime 125334971 := by
  refine fastPratt 125334971 2 27 [2, 5, 3469, 3613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime3469 | exact ecPrime3613

private theorem ecPrime250669943 : Nat.Prime 250669943 := by
  refine fastPratt 250669943 5 28 [2, 125334971] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime125334971

private theorem ecPrime80214381761 : Nat.Prime 80214381761 := by
  refine fastPratt 80214381761 3 37 [2, 2, 2, 2, 2, 2, 5, 250669943] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime250669943

private theorem ecPrime13394678752742347 : Nat.Prime 13394678752742347 := by
  refine fastPratt 13394678752742347 7 54 [2, 3, 3, 9277, 80214381761] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime9277 | exact ecPrime80214381761

private theorem ecPrime185703826228019898809 : Nat.Prime 185703826228019898809 := by
  refine fastPratt 185703826228019898809 3 68 [2, 2, 2, 1733, 13394678752742347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1733 | exact ecPrime13394678752742347

private theorem ecPrime24884312714554666440407 : Nat.Prime 24884312714554666440407 := by
  refine fastPratt 24884312714554666440407 5 75 [2, 67, 185703826228019898809] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime185703826228019898809

private theorem ecPrime1465828205189639409140115177788326003 : Nat.Prime 1465828205189639409140115177788326003 := by
  refine fastPratt 1465828205189639409140115177788326003 2 121 [2, 3, 3, 1223, 35381, 75629, 24884312714554666440407] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1223 | exact ecPrime35381 | exact ecPrime75629 | exact ecPrime24884312714554666440407

public theorem primeLeaf : Nat.Prime 1465828205189639409140115177788326003 := ecPrime1465828205189639409140115177788326003

end TailCertificate.DNew.P1091F0

public theorem TailCertificate.DNew.prime_1465828205189639409140115177788326003 : Nat.Prime 1465828205189639409140115177788326003 := TailCertificate.DNew.P1091F0.primeLeaf

#print axioms TailCertificate.DNew.prime_1465828205189639409140115177788326003


namespace TailCertificate.DNew.P1091F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime4013 : Nat.Prime 4013 := by norm_num

private theorem ecPrime4441 : Nat.Prime 4441 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime39041 : Nat.Prime 39041 := by norm_num

private theorem ecPrime106191521 : Nat.Prime 106191521 := by
  refine fastPratt 106191521 3 27 [2, 2, 2, 2, 2, 5, 17, 39041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime39041

private theorem ecPrime849532169 : Nat.Prime 849532169 := by
  refine fastPratt 849532169 3 30 [2, 2, 2, 106191521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime106191521

private theorem ecPrime1744939075127 : Nat.Prime 1744939075127 := by
  refine fastPratt 1744939075127 5 41 [2, 13, 79, 849532169] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime79 | exact ecPrime849532169

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2657 : Nat.Prime 2657 := by norm_num

private theorem ecPrime1559 : Nat.Prime 1559 := by norm_num

private theorem ecPrime6131 : Nat.Prime 6131 := by norm_num

private theorem ecPrime401445619 : Nat.Prime 401445619 := by
  refine fastPratt 401445619 11 29 [2, 3, 7, 1559, 6131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime1559 | exact ecPrime6131

private theorem ecPrime806380603320349 : Nat.Prime 806380603320349 := by
  refine fastPratt 806380603320349 2 50 [2, 2, 3, 3, 3, 7, 2657, 401445619] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime2657 | exact ecPrime401445619

private theorem ecPrime3623864887374080039690967745932332048272808627693615293 : Nat.Prime 3623864887374080039690967745932332048272808627693615293 := by
  refine blsCheck 3623864887374080039690967745932332048272808627693615293 1754495814544211766083938417416914057308068854936892224 5254376011235394084 4343433960946398139 131259184085423511 4343433960946398138 63 [2, 2, 3, 3, 181, 806380603320349] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime181 | exact ecPrime806380603320349

private theorem ecPrime460469172456303618090916553700850364337097986115502428692605794183055051265019 : Nat.Prime 460469172456303618090916553700850364337097986115502428692605794183055051265019 := by
  refine fastPratt 460469172456303618090916553700850364337097986115502428692605794183055051265019 2 258 [2, 3, 3, 227, 4013, 4441, 1744939075127, 3623864887374080039690967745932332048272808627693615293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime227 | exact ecPrime4013 | exact ecPrime4441 | exact ecPrime1744939075127 | exact ecPrime3623864887374080039690967745932332048272808627693615293

public theorem primeLeaf : Nat.Prime 460469172456303618090916553700850364337097986115502428692605794183055051265019 := ecPrime460469172456303618090916553700850364337097986115502428692605794183055051265019

end TailCertificate.DNew.P1091F1

public theorem TailCertificate.DNew.prime_460469172456303618090916553700850364337097986115502428692605794183055051265019 : Nat.Prime 460469172456303618090916553700850364337097986115502428692605794183055051265019 := TailCertificate.DNew.P1091F1.primeLeaf

#print axioms TailCertificate.DNew.prime_460469172456303618090916553700850364337097986115502428692605794183055051265019

