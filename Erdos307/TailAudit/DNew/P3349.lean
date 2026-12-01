module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3349F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime13297 : Nat.Prime 13297 := by norm_num

private theorem ecPrime28056671 : Nat.Prime 28056671 := by
  refine fastPratt 28056671 11 25 [2, 5, 211, 13297] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime211 | exact ecPrime13297

public theorem primeLeaf : Nat.Prime 28056671 := ecPrime28056671

end TailCertificate.DNew.P3349F0

public theorem TailCertificate.DNew.prime_28056671 : Nat.Prime 28056671 := TailCertificate.DNew.P3349F0.primeLeaf

#print axioms TailCertificate.DNew.prime_28056671


namespace TailCertificate.DNew.P3349F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime196519 : Nat.Prime 196519 := by norm_num

private theorem ecPrime4323419 : Nat.Prime 4323419 := by
  refine fastPratt 4323419 2 23 [2, 11, 196519] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime196519

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime226819 : Nat.Prime 226819 := by norm_num

private theorem ecPrime27366165989 : Nat.Prime 27366165989 := by
  refine fastPratt 27366165989 2 35 [2, 2, 7, 31, 139, 226819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime31 | exact ecPrime139 | exact ecPrime226819

private theorem ecPrime2129677235891935039 : Nat.Prime 2129677235891935039 := by
  refine fastPratt 2129677235891935039 3 61 [2, 3, 3, 4323419, 27366165989] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4323419 | exact ecPrime27366165989

private theorem ecPrime1699482434241764161123 : Nat.Prime 1699482434241764161123 := by
  refine fastPratt 1699482434241764161123 2 71 [2, 3, 7, 19, 2129677235891935039] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime2129677235891935039

public theorem primeLeaf : Nat.Prime 1699482434241764161123 := ecPrime1699482434241764161123

end TailCertificate.DNew.P3349F1

public theorem TailCertificate.DNew.prime_1699482434241764161123 : Nat.Prime 1699482434241764161123 := TailCertificate.DNew.P3349F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1699482434241764161123


namespace TailCertificate.DNew.P3349F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime34877 : Nat.Prime 34877 := by norm_num

private theorem ecPrime7533433 : Nat.Prime 7533433 := by
  refine fastPratt 7533433 5 23 [2, 2, 2, 3, 3, 3, 34877] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime34877

private theorem ecPrime3917385161 : Nat.Prime 3917385161 := by
  refine fastPratt 3917385161 6 32 [2, 2, 2, 5, 13, 7533433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime7533433

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime1109 : Nat.Prime 1109 := by norm_num

private theorem ecPrime6099109633 : Nat.Prime 6099109633 := by
  refine fastPratt 6099109633 13 33 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 31, 1109] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime31 | exact ecPrime1109

private theorem ecPrime9953746921057 : Nat.Prime 9953746921057 := by
  refine fastPratt 9953746921057 10 44 [2, 2, 2, 2, 2, 3, 17, 6099109633] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime6099109633

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime677 : Nat.Prime 677 := by norm_num

private theorem ecPrime67057 : Nat.Prime 67057 := by norm_num

private theorem ecPrime90795179 : Nat.Prime 90795179 := by
  refine fastPratt 90795179 2 27 [2, 677, 67057] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime677 | exact ecPrime67057

private theorem ecPrime131100132130064569639 : Nat.Prime 131100132130064569639 := by
  refine partialOrder 131100132130064569639 90757752221397122443 272930308074 38 [2, 3, 3, 167, 90795179] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime167 | exact ecPrime90795179

private theorem ecPrime102546681204284748072418018974100243066128945972171647721962390374399 : Nat.Prime 102546681204284748072418018974100243066128945972171647721962390374399 := by
  refine partialOrder 102546681204284748072418018974100243066128945972171647721962390374399 49365520701643015838973715894077917198584799939075471093375364866832 25046971076344846134315919430105791062 125 [2, 3, 7, 457, 9953746921057, 131100132130064569639] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime457 | exact ecPrime9953746921057 | exact ecPrime131100132130064569639

private theorem ecPrime39368055031427342808316342689979360080347174117067681309631622341570467935537423 : Nat.Prime 39368055031427342808316342689979360080347174117067681309631622341570467935537423 := by
  refine fastPratt 39368055031427342808316342689979360080347174117067681309631622341570467935537423 5 265 [2, 7, 7, 3917385161, 102546681204284748072418018974100243066128945972171647721962390374399] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime3917385161 | exact ecPrime102546681204284748072418018974100243066128945972171647721962390374399

private theorem ecPrime1181041650942820284249490280699380802410415223512030439288948670247114038066122691 : Nat.Prime 1181041650942820284249490280699380802410415223512030439288948670247114038066122691 := by
  refine fastPratt 1181041650942820284249490280699380802410415223512030439288948670247114038066122691 10 270 [2, 3, 5, 39368055031427342808316342689979360080347174117067681309631622341570467935537423] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime39368055031427342808316342689979360080347174117067681309631622341570467935537423

public theorem primeLeaf : Nat.Prime 1181041650942820284249490280699380802410415223512030439288948670247114038066122691 := ecPrime1181041650942820284249490280699380802410415223512030439288948670247114038066122691

end TailCertificate.DNew.P3349F2

public theorem TailCertificate.DNew.prime_1181041650942820284249490280699380802410415223512030439288948670247114038066122691 : Nat.Prime 1181041650942820284249490280699380802410415223512030439288948670247114038066122691 := TailCertificate.DNew.P3349F2.primeLeaf

#print axioms TailCertificate.DNew.prime_1181041650942820284249490280699380802410415223512030439288948670247114038066122691

