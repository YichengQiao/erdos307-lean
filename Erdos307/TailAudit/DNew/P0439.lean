module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0439F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime240353 : Nat.Prime 240353 := by norm_num

public theorem primeLeaf : Nat.Prime 240353 := ecPrime240353

end TailCertificate.DNew.P0439F0

public theorem TailCertificate.DNew.prime_240353 : Nat.Prime 240353 := TailCertificate.DNew.P0439F0.primeLeaf

#print axioms TailCertificate.DNew.prime_240353


namespace TailCertificate.DNew.P0439F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime3001 : Nat.Prime 3001 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime3205589 : Nat.Prime 3205589 := by
  refine fastPratt 3205589 3 22 [2, 2, 17, 17, 47, 59] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime47 | exact ecPrime59

private theorem ecPrime57700603 : Nat.Prime 57700603 := by
  refine fastPratt 57700603 2 26 [2, 3, 3, 3205589] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime3205589

private theorem ecPrime185439289386006349 : Nat.Prime 185439289386006349 := by
  refine fastPratt 185439289386006349 10 58 [2, 2, 3, 7, 11, 19, 61, 3001, 57700603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime19 | exact ecPrime61 | exact ecPrime3001 | exact ecPrime57700603

public theorem primeLeaf : Nat.Prime 185439289386006349 := ecPrime185439289386006349

end TailCertificate.DNew.P0439F1

public theorem TailCertificate.DNew.prime_185439289386006349 : Nat.Prime 185439289386006349 := TailCertificate.DNew.P0439F1.primeLeaf

#print axioms TailCertificate.DNew.prime_185439289386006349


namespace TailCertificate.DNew.P0439F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime1303 : Nat.Prime 1303 := by norm_num

private theorem ecPrime82003 : Nat.Prime 82003 := by norm_num

private theorem ecPrime47660579352787066849765294591 : Nat.Prime 47660579352787066849765294591 := by
  refine blsCheck 47660579352787066849765294591 15727344111990370834158185251 195535333470 93542420407 1246547 93542420406 38 [2, 3, 5, 61, 1303, 82003] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime61 | exact ecPrime1303 | exact ecPrime82003

public theorem primeLeaf : Nat.Prime 47660579352787066849765294591 := ecPrime47660579352787066849765294591

end TailCertificate.DNew.P0439F2

public theorem TailCertificate.DNew.prime_47660579352787066849765294591 : Nat.Prime 47660579352787066849765294591 := TailCertificate.DNew.P0439F2.primeLeaf

#print axioms TailCertificate.DNew.prime_47660579352787066849765294591


namespace TailCertificate.DNew.P0439F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime4721 : Nat.Prime 4721 := by norm_num

private theorem ecPrime7537 : Nat.Prime 7537 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime35839 : Nat.Prime 35839 := by norm_num

private theorem ecPrime182681 : Nat.Prime 182681 := by norm_num

private theorem ecPrime1702247133341 : Nat.Prime 1702247133341 := by
  refine fastPratt 1702247133341 2 41 [2, 2, 5, 13, 35839, 182681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime35839 | exact ecPrime182681

private theorem ecPrime1072487122091661197987077957332378200811231169165711007879 : Nat.Prime 1072487122091661197987077957332378200811231169165711007879 := by
  refine blsCheck 1072487122091661197987077957332378200811231169165711007879 793669131212420682105602791030785698981988812226927907331 12235071076848976798114 10862608822395703546661 7164387918119 10862608822395703546660 74 [2, 101, 4721, 7537, 1702247133341] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime101 | exact ecPrime4721 | exact ecPrime7537 | exact ecPrime1702247133341

public theorem primeLeaf : Nat.Prime 1072487122091661197987077957332378200811231169165711007879 := ecPrime1072487122091661197987077957332378200811231169165711007879

end TailCertificate.DNew.P0439F3

public theorem TailCertificate.DNew.prime_1072487122091661197987077957332378200811231169165711007879 : Nat.Prime 1072487122091661197987077957332378200811231169165711007879 := TailCertificate.DNew.P0439F3.primeLeaf

#print axioms TailCertificate.DNew.prime_1072487122091661197987077957332378200811231169165711007879

