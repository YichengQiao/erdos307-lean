module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0138F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime12539 : Nat.Prime 12539 := by norm_num

private theorem ecPrime76613291 : Nat.Prime 76613291 := by
  refine fastPratt 76613291 2 27 [2, 5, 13, 47, 12539] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime47 | exact ecPrime12539

private theorem ecPrime81822994789 : Nat.Prime 81822994789 := by
  refine fastPratt 81822994789 2 37 [2, 2, 3, 89, 76613291] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime89 | exact ecPrime76613291

public theorem primeLeaf : Nat.Prime 81822994789 := ecPrime81822994789

end TailCertificate.DNew.P0138F0

public theorem TailCertificate.DNew.prime_81822994789 : Nat.Prime 81822994789 := TailCertificate.DNew.P0138F0.primeLeaf

#print axioms TailCertificate.DNew.prime_81822994789


namespace TailCertificate.DNew.P0138F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime233 : Nat.Prime 233 := by norm_num

private theorem ecPrime563 : Nat.Prime 563 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime673 : Nat.Prime 673 := by norm_num

private theorem ecPrime21247 : Nat.Prime 21247 := by norm_num

private theorem ecPrime14899798703 : Nat.Prime 14899798703 := by
  refine fastPratt 14899798703 5 34 [2, 521, 673, 21247] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime521 | exact ecPrime673 | exact ecPrime21247

private theorem ecPrime29799597407 : Nat.Prime 29799597407 := by
  refine fastPratt 29799597407 5 35 [2, 14899798703] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime14899798703

private theorem ecPrime178797584443 : Nat.Prime 178797584443 := by
  refine fastPratt 178797584443 2 38 [2, 3, 29799597407] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29799597407

private theorem ecPrime22170900470933 : Nat.Prime 22170900470933 := by
  refine fastPratt 22170900470933 2 45 [2, 2, 31, 178797584443] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime178797584443

private theorem ecPrime2510837358586238777903892274802711806303 : Nat.Prime 2510837358586238777903892274802711806303 := by
  refine partialOrder 2510837358586238777903892274802711806303 652826142467439744699894797499474226030 1169159334256361042814 70 [2, 3, 67, 233, 563, 22170900470933] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime67 | exact ecPrime233 | exact ecPrime563 | exact ecPrime22170900470933

public theorem primeLeaf : Nat.Prime 2510837358586238777903892274802711806303 := ecPrime2510837358586238777903892274802711806303

end TailCertificate.DNew.P0138F1

public theorem TailCertificate.DNew.prime_2510837358586238777903892274802711806303 : Nat.Prime 2510837358586238777903892274802711806303 := TailCertificate.DNew.P0138F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2510837358586238777903892274802711806303


namespace TailCertificate.DNew.P0138F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime10271 : Nat.Prime 10271 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime9733 : Nat.Prime 9733 := by norm_num

private theorem ecPrime217882939 : Nat.Prime 217882939 := by
  refine fastPratt 217882939 2 28 [2, 3, 7, 13, 41, 9733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime41 | exact ecPrime9733

private theorem ecPrime521 : Nat.Prime 521 := by norm_num

private theorem ecPrime16937 : Nat.Prime 16937 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime1697351 : Nat.Prime 1697351 := by
  refine fastPratt 1697351 13 21 [2, 5, 5, 83, 409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime83 | exact ecPrime409

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime571 : Nat.Prime 571 := by norm_num

private theorem ecPrime64327 : Nat.Prime 64327 := by norm_num

private theorem ecPrime85509109177 : Nat.Prime 85509109177 := by
  refine fastPratt 85509109177 10 37 [2, 2, 2, 3, 97, 571, 64327] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime571 | exact ecPrime64327

private theorem ecPrime177648014081722499689448041459741 : Nat.Prime 177648014081722499689448041459741 := by
  refine blsCheck 177648014081722499689448041459741 146742385720464373445258168602983 1954738235786220 962759006201597 46 962759006201596 51 [2, 2, 3, 3, 5, 127, 85509109177] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime127 | exact ecPrime85509109177

private theorem ecPrime37250685053318487071688559091502768572690389499 : Nat.Prime 37250685053318487071688559091502768572690389499 := by
  refine fastPratt 37250685053318487071688559091502768572690389499 6 155 [2, 7, 521, 16937, 1697351, 177648014081722499689448041459741] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime521 | exact ecPrime16937 | exact ecPrime1697351 | exact ecPrime177648014081722499689448041459741

private theorem ecPrime3302651628178350466473684384879168058877718288708551015589790159 : Nat.Prime 3302651628178350466473684384879168058877718288708551015589790159 := by
  refine fastPratt 3302651628178350466473684384879168058877718288708551015589790159 3 212 [2, 3, 3, 31, 71, 10271, 217882939, 37250685053318487071688559091502768572690389499] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime71 | exact ecPrime10271 | exact ecPrime217882939 | exact ecPrime37250685053318487071688559091502768572690389499

public theorem primeLeaf : Nat.Prime 3302651628178350466473684384879168058877718288708551015589790159 := ecPrime3302651628178350466473684384879168058877718288708551015589790159

end TailCertificate.DNew.P0138F2

public theorem TailCertificate.DNew.prime_3302651628178350466473684384879168058877718288708551015589790159 : Nat.Prime 3302651628178350466473684384879168058877718288708551015589790159 := TailCertificate.DNew.P0138F2.primeLeaf

#print axioms TailCertificate.DNew.prime_3302651628178350466473684384879168058877718288708551015589790159

