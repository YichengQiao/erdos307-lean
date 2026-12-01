module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1019F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime179 : Nat.Prime 179 := by norm_num

private theorem ecPrime16193 : Nat.Prime 16193 := by norm_num

private theorem ecPrime46376753 : Nat.Prime 46376753 := by
  refine fastPratt 46376753 3 26 [2, 2, 2, 2, 179, 16193] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime179 | exact ecPrime16193

private theorem ecPrime927535061 : Nat.Prime 927535061 := by
  refine fastPratt 927535061 2 30 [2, 2, 5, 46376753] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime46376753

public theorem primeLeaf : Nat.Prime 927535061 := ecPrime927535061

end TailCertificate.DNew.P1019F0

public theorem TailCertificate.DNew.prime_927535061 : Nat.Prime 927535061 := TailCertificate.DNew.P1019F0.primeLeaf

#print axioms TailCertificate.DNew.prime_927535061


namespace TailCertificate.DNew.P1019F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime119609857 : Nat.Prime 119609857 := by
  refine fastPratt 119609857 5 27 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 101, 257] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime101 | exact ecPrime257

private theorem ecPrime5502053423 : Nat.Prime 5502053423 := by
  refine fastPratt 5502053423 5 33 [2, 23, 119609857] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime119609857

private theorem ecPrime2837046164505180229628659 : Nat.Prime 2837046164505180229628659 := by
  refine partialOrder 2837046164505180229628659 2725852473786867680302419 45259891457598 46 [2, 3, 3, 457, 5502053423] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime457 | exact ecPrime5502053423

private theorem ecPrime34044553974062162755543909 : Nat.Prime 34044553974062162755543909 := by
  refine fastPratt 34044553974062162755543909 2 85 [2, 2, 3, 2837046164505180229628659] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2837046164505180229628659

public theorem primeLeaf : Nat.Prime 34044553974062162755543909 := ecPrime34044553974062162755543909

end TailCertificate.DNew.P1019F1

public theorem TailCertificate.DNew.prime_34044553974062162755543909 : Nat.Prime 34044553974062162755543909 := TailCertificate.DNew.P1019F1.primeLeaf

#print axioms TailCertificate.DNew.prime_34044553974062162755543909


namespace TailCertificate.DNew.P1019F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime607 : Nat.Prime 607 := by norm_num

private theorem ecPrime6353 : Nat.Prime 6353 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime1361 : Nat.Prime 1361 := by norm_num

private theorem ecPrime6589963 : Nat.Prime 6589963 := by
  refine fastPratt 6589963 2 23 [2, 3, 3, 269, 1361] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime269 | exact ecPrime1361

private theorem ecPrime455894073704491172366086046491031 : Nat.Prime 455894073704491172366086046491031 := by
  refine partialOrder 455894073704491172366086046491031 69059395109321488818223764734157 45996956606431130 56 [2, 5, 181, 607, 6353, 6589963] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime181 | exact ecPrime607 | exact ecPrime6353 | exact ecPrime6589963

public theorem primeLeaf : Nat.Prime 455894073704491172366086046491031 := ecPrime455894073704491172366086046491031

end TailCertificate.DNew.P1019F2

public theorem TailCertificate.DNew.prime_455894073704491172366086046491031 : Nat.Prime 455894073704491172366086046491031 := TailCertificate.DNew.P1019F2.primeLeaf

#print axioms TailCertificate.DNew.prime_455894073704491172366086046491031


namespace TailCertificate.DNew.P1019F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime3407 : Nat.Prime 3407 := by norm_num

private theorem ecPrime68903 : Nat.Prime 68903 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime26321 : Nat.Prime 26321 := by norm_num

private theorem ecPrime1473977 : Nat.Prime 1473977 := by
  refine fastPratt 1473977 3 21 [2, 2, 2, 7, 26321] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime26321

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime1069 : Nat.Prime 1069 := by norm_num

private theorem ecPrime4021579 : Nat.Prime 4021579 := by
  refine fastPratt 4021579 2 22 [2, 3, 3, 11, 19, 1069] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime19 | exact ecPrime1069

private theorem ecPrime1422651587923921 : Nat.Prime 1422651587923921 := by
  refine fastPratt 1422651587923921 23 51 [2, 2, 2, 2, 3, 5, 1473977, 4021579] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime1473977 | exact ecPrime4021579

private theorem ecPrime22159221133502993497 : Nat.Prime 22159221133502993497 := by
  refine fastPratt 22159221133502993497 14 65 [2, 2, 2, 3, 11, 59, 1422651587923921] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime59 | exact ecPrime1422651587923921

private theorem ecPrime1329553268010179609821 : Nat.Prime 1329553268010179609821 := by
  refine fastPratt 1329553268010179609821 2 71 [2, 2, 3, 5, 22159221133502993497] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime22159221133502993497

private theorem ecPrime7977319608061077658927 : Nat.Prime 7977319608061077658927 := by
  refine fastPratt 7977319608061077658927 3 73 [2, 3, 1329553268010179609821] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1329553268010179609821

private theorem ecPrime209947936095057486759172925410850371 : Nat.Prime 209947936095057486759172925410850371 := by
  refine fastPratt 209947936095057486759172925410850371 2 118 [2, 3, 5, 37, 101, 3407, 68903, 7977319608061077658927] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime37 | exact ecPrime101 | exact ecPrime3407 | exact ecPrime68903 | exact ecPrime7977319608061077658927

private theorem ecPrime549223800824670385361996372874784570537 : Nat.Prime 549223800824670385361996372874784570537 := by
  refine fastPratt 549223800824670385361996372874784570537 5 129 [2, 2, 2, 3, 109, 209947936095057486759172925410850371] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime109 | exact ecPrime209947936095057486759172925410850371

public theorem primeLeaf : Nat.Prime 549223800824670385361996372874784570537 := ecPrime549223800824670385361996372874784570537

end TailCertificate.DNew.P1019F3

public theorem TailCertificate.DNew.prime_549223800824670385361996372874784570537 : Nat.Prime 549223800824670385361996372874784570537 := TailCertificate.DNew.P1019F3.primeLeaf

#print axioms TailCertificate.DNew.prime_549223800824670385361996372874784570537

