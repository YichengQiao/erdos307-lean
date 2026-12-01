module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1323F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7907 : Nat.Prime 7907 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime73 : Nat.Prime 73 := by norm_num

private theorem ecPrime11621 : Nat.Prime 11621 := by norm_num

private theorem ecPrime432649831 : Nat.Prime 432649831 := by
  refine fastPratt 432649831 3 29 [2, 3, 5, 17, 73, 11621] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime73 | exact ecPrime11621

private theorem ecPrime17305993241 : Nat.Prime 17305993241 := by
  refine fastPratt 17305993241 3 35 [2, 2, 2, 5, 432649831] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime432649831

private theorem ecPrime1368384885565871 : Nat.Prime 1368384885565871 := by
  refine fastPratt 1368384885565871 17 51 [2, 5, 7907, 17305993241] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7907 | exact ecPrime17305993241

private theorem ecPrime2736769771131743 : Nat.Prime 2736769771131743 := by
  refine fastPratt 2736769771131743 5 52 [2, 1368384885565871] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime1368384885565871

public theorem primeLeaf : Nat.Prime 2736769771131743 := ecPrime2736769771131743

end TailCertificate.DNew.P1323F0

public theorem TailCertificate.DNew.prime_2736769771131743 : Nat.Prime 2736769771131743 := TailCertificate.DNew.P1323F0.primeLeaf

#print axioms TailCertificate.DNew.prime_2736769771131743


namespace TailCertificate.DNew.P1323F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime10867 : Nat.Prime 10867 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime47947 : Nat.Prime 47947 := by norm_num

private theorem ecPrime1403600479 : Nat.Prime 1403600479 := by
  refine fastPratt 1403600479 3 31 [2, 3, 7, 17, 41, 47947] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime17 | exact ecPrime41 | exact ecPrime47947

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime2851 : Nat.Prime 2851 := by norm_num

private theorem ecPrime74599267 : Nat.Prime 74599267 := by
  refine fastPratt 74599267 3 27 [2, 3, 7, 7, 89, 2851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime89 | exact ecPrime2851

private theorem ecPrime1342786807 : Nat.Prime 1342786807 := by
  refine fastPratt 1342786807 3 31 [2, 3, 3, 74599267] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime74599267

private theorem ecPrime13427868071 : Nat.Prime 13427868071 := by
  refine fastPratt 13427868071 7 34 [2, 5, 1342786807] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1342786807

private theorem ecPrime162342924978391 : Nat.Prime 162342924978391 := by
  refine fastPratt 162342924978391 12 48 [2, 3, 5, 13, 31, 13427868071] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime31 | exact ecPrime13427868071

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime149749 : Nat.Prime 149749 := by norm_num

private theorem ecPrime3593977 : Nat.Prime 3593977 := by
  refine fastPratt 3593977 10 22 [2, 2, 2, 3, 149749] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime149749

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime63443 : Nat.Prime 63443 := by norm_num

private theorem ecPrime7359389 : Nat.Prime 7359389 := by
  refine fastPratt 7359389 2 23 [2, 2, 29, 63443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime63443

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime1609 : Nat.Prime 1609 := by norm_num

private theorem ecPrime428809 : Nat.Prime 428809 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime829 : Nat.Prime 829 := by norm_num

private theorem ecPrime967 : Nat.Prime 967 := by norm_num

private theorem ecPrime991 : Nat.Prime 991 := by norm_num

private theorem ecPrime198607053251 : Nat.Prime 198607053251 := by
  refine fastPratt 198607053251 2 38 [2, 5, 5, 5, 829, 967, 991] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime829 | exact ecPrime967 | exact ecPrime991

private theorem ecPrime53522292469424985285543551948561 : Nat.Prime 53522292469424985285543551948561 := by
  refine partialOrder 53522292469424985285543551948561 45120057164902938738479380660535 79622473296488724560 67 [2, 2, 2, 2, 5, 7, 19, 41, 919, 198607053251] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime19 | exact ecPrime41 | exact ecPrime919 | exact ecPrime198607053251

private theorem ecPrime105687657541247353553338667112297188733903343 : Nat.Prime 105687657541247353553338667112297188733903343 := by
  refine fastPratt 105687657541247353553338667112297188733903343 33 147 [2, 3, 3, 3, 53, 1609, 428809, 53522292469424985285543551948561] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime1609 | exact ecPrime428809 | exact ecPrime53522292469424985285543551948561

private theorem ecPrime843352749242201288921990251320426198251966458730293279900125143521 : Nat.Prime 843352749242201288921990251320426198251966458730293279900125143521 := by
  refine fastPratt 843352749242201288921990251320426198251966458730293279900125143521 29 220 [2, 2, 2, 2, 2, 3, 5, 43, 47, 311, 3593977, 7359389, 105687657541247353553338667112297188733903343] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime43 | exact ecPrime47 | exact ecPrime311 | exact ecPrime3593977 | exact ecPrime7359389 | exact ecPrime105687657541247353553338667112297188733903343

private theorem ecPrime33413024489043167296502729404829137218807774719378030881448879643951106994777321997699996565169 : Nat.Prime 33413024489043167296502729404829137218807774719378030881448879643951106994777321997699996565169 := by
  refine fastPratt 33413024489043167296502729404829137218807774719378030881448879643951106994777321997699996565169 3 315 [2, 2, 2, 2, 10867, 1403600479, 162342924978391, 843352749242201288921990251320426198251966458730293279900125143521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime10867 | exact ecPrime1403600479 | exact ecPrime162342924978391 | exact ecPrime843352749242201288921990251320426198251966458730293279900125143521

public theorem primeLeaf : Nat.Prime 33413024489043167296502729404829137218807774719378030881448879643951106994777321997699996565169 := ecPrime33413024489043167296502729404829137218807774719378030881448879643951106994777321997699996565169

end TailCertificate.DNew.P1323F1

public theorem TailCertificate.DNew.prime_33413024489043167296502729404829137218807774719378030881448879643951106994777321997699996565169 : Nat.Prime 33413024489043167296502729404829137218807774719378030881448879643951106994777321997699996565169 := TailCertificate.DNew.P1323F1.primeLeaf

#print axioms TailCertificate.DNew.prime_33413024489043167296502729404829137218807774719378030881448879643951106994777321997699996565169

