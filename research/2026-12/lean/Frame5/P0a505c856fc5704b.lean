module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime509 : Nat.Prime 509 := by norm_num

private theorem ecPrime394527937 : Nat.Prime 394527937 := by
  refine fastPratt 394527937 7 29 [2, 2, 2, 2, 2, 2, 3, 11, 367, 509] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime367 | exact ecPrime509

private theorem ecPrime1867695253759 : Nat.Prime 1867695253759 := by
  refine fastPratt 1867695253759 3 41 [2, 3, 3, 263, 394527937] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime263 | exact ecPrime394527937

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime967 : Nat.Prime 967 := by norm_num

private theorem ecPrime1741 : Nat.Prime 1741 := by norm_num

private theorem ecPrime131316667 : Nat.Prime 131316667 := by
  refine fastPratt 131316667 2 27 [2, 3, 13, 967, 1741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime967 | exact ecPrime1741

private theorem ecPrime47274000121 : Nat.Prime 47274000121 := by
  refine fastPratt 47274000121 11 36 [2, 2, 2, 3, 3, 5, 131316667] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime131316667

private theorem ecPrime809141786071037 : Nat.Prime 809141786071037 := by
  refine fastPratt 809141786071037 2 50 [2, 2, 11, 389, 47274000121] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime389 | exact ecPrime47274000121

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1321 : Nat.Prime 1321 := by norm_num

private theorem ecPrime4493 : Nat.Prime 4493 := by norm_num

private theorem ecPrime7312231697 : Nat.Prime 7312231697 := by
  refine fastPratt 7312231697 3 33 [2, 2, 2, 2, 7, 11, 1321, 4493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime1321 | exact ecPrime4493

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime997 : Nat.Prime 997 := by norm_num

private theorem ecPrime64763 : Nat.Prime 64763 := by norm_num

private theorem ecPrime9769 : Nat.Prime 9769 := by norm_num

private theorem ecPrime1113667 : Nat.Prime 1113667 := by
  refine fastPratt 1113667 3 21 [2, 3, 19, 9769] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime9769

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime404773 : Nat.Prime 404773 := by norm_num

private theorem ecPrime38048663 : Nat.Prime 38048663 := by
  refine fastPratt 38048663 5 26 [2, 47, 404773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime47 | exact ecPrime404773

private theorem ecPrime446539108969 : Nat.Prime 446539108969 := by
  refine fastPratt 446539108969 19 39 [2, 2, 2, 3, 3, 163, 38048663] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime163 | exact ecPrime38048663

private theorem ecPrime63491885657791939643358306960237477997236259078475302882504343479787993189 : Nat.Prime 63491885657791939643358306960237477997236259078475302882504343479787993189 := by
  refine blsCheck 63491885657791939643358306960237477997236259078475302882504343479787993189 57913236664774663867817959139234176247532327837977225576381331061993777582 5265999541693980923685875092 5050251054458782612558341873 2289584052787332073 5050251054458782612558341872 93 [2, 2, 41, 997, 64763, 1113667, 446539108969] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime41 | exact ecPrime997 | exact ecPrime64763 | exact ecPrime1113667 | exact ecPrime446539108969

private theorem ecPrime35284320789499649622936937063900719599663559954381165132853403262114159240383569291709 : Nat.Prime 35284320789499649622936937063900719599663559954381165132853403262114159240383569291709 := by
  refine fastPratt 35284320789499649622936937063900719599663559954381165132853403262114159240383569291709 2 285 [2, 2, 19, 7312231697, 63491885657791939643358306960237477997236259078475302882504343479787993189] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime7312231697 | exact ecPrime63491885657791939643358306960237477997236259078475302882504343479787993189

private theorem ecPrime213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389 : Nat.Prime 213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389 := by
  refine fastPratt 213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389 2 377 [2, 2, 1867695253759, 809141786071037, 35284320789499649622936937063900719599663559954381165132853403262114159240383569291709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1867695253759 | exact ecPrime809141786071037 | exact ecPrime35284320789499649622936937063900719599663559954381165132853403262114159240383569291709

public theorem primeLeaf : Nat.Prime 213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389 := ecPrime213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389

end TailCertificate.WF213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389.P0

public theorem TailCertificate.WF213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389.prime_213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389 : Nat.Prime 213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389 := TailCertificate.WF213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389.P0.primeLeaf

#print axioms TailCertificate.WF213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389.prime_213290935022680867911393522758760255479452710152995879158292135539653079770669302345938911525614846016626725255389

