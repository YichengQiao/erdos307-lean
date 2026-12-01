module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0421F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime4517 : Nat.Prime 4517 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime3011 : Nat.Prime 3011 := by norm_num

private theorem ecPrime37396621 : Nat.Prime 37396621 := by
  refine fastPratt 37396621 6 26 [2, 2, 3, 3, 3, 5, 23, 3011] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime23 | exact ecPrime3011

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime181 : Nat.Prime 181 := by norm_num

private theorem ecPrime12765569 : Nat.Prime 12765569 := by
  refine fastPratt 12765569 3 24 [2, 2, 2, 2, 2, 2, 2, 19, 29, 181] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime29 | exact ecPrime181

private theorem ecPrime25531139 : Nat.Prime 25531139 := by
  refine fastPratt 25531139 2 25 [2, 12765569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime12765569

private theorem ecPrime51062279 : Nat.Prime 51062279 := by
  refine fastPratt 51062279 7 26 [2, 25531139] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime25531139

private theorem ecPrime3471574071799532863 : Nat.Prime 3471574071799532863 := by
  refine fastPratt 3471574071799532863 3 62 [2, 3, 3, 101, 37396621, 51062279] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime101 | exact ecPrime37396621 | exact ecPrime51062279

private theorem ecPrime13365560176428201522551 : Nat.Prime 13365560176428201522551 := by
  refine fastPratt 13365560176428201522551 14 74 [2, 5, 5, 7, 11, 3471574071799532863] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime3471574071799532863

private theorem ecPrime96354087565814193298671135733 : Nat.Prime 96354087565814193298671135733 := by
  refine fastPratt 96354087565814193298671135733 6 97 [2, 2, 3, 7, 19, 4517, 13365560176428201522551] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime19 | exact ecPrime4517 | exact ecPrime13365560176428201522551

public theorem primeLeaf : Nat.Prime 96354087565814193298671135733 := ecPrime96354087565814193298671135733

end TailCertificate.DNew.P0421F0

public theorem TailCertificate.DNew.prime_96354087565814193298671135733 : Nat.Prime 96354087565814193298671135733 := TailCertificate.DNew.P0421F0.primeLeaf

#print axioms TailCertificate.DNew.prime_96354087565814193298671135733


namespace TailCertificate.DNew.P0421F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime6577 : Nat.Prime 6577 := by norm_num

private theorem ecPrime13187 : Nat.Prime 13187 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime2269 : Nat.Prime 2269 := by norm_num

private theorem ecPrime29732977 : Nat.Prime 29732977 := by
  refine fastPratt 29732977 5 25 [2, 2, 2, 2, 3, 3, 7, 13, 2269] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime13 | exact ecPrime2269

private theorem ecPrime297329771 : Nat.Prime 297329771 := by
  refine fastPratt 297329771 2 29 [2, 5, 29732977] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime29732977

private theorem ecPrime594659543 : Nat.Prime 594659543 := by
  refine fastPratt 594659543 5 30 [2, 297329771] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime297329771

private theorem ecPrime42815487097 : Nat.Prime 42815487097 := by
  refine fastPratt 42815487097 13 36 [2, 2, 2, 3, 3, 594659543] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime594659543

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime36791 : Nat.Prime 36791 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime1667 : Nat.Prime 1667 := by norm_num

private theorem ecPrime1164732901 : Nat.Prime 1164732901 := by
  refine fastPratt 1164732901 11 31 [2, 2, 3, 5, 5, 17, 137, 1667] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime137 | exact ecPrime1667

private theorem ecPrime728111832916710381427229 : Nat.Prime 728111832916710381427229 := by
  refine partialOrder 728111832916710381427229 181705920142789411437505 171406752642764 48 [2, 2, 36791, 1164732901] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime36791 | exact ecPrime1164732901

private theorem ecPrime32036920648335256782798077 : Nat.Prime 32036920648335256782798077 := by
  refine fastPratt 32036920648335256782798077 3 85 [2, 2, 11, 728111832916710381427229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime728111832916710381427229

private theorem ecPrime928664028723572539532755791024270669712337221069415613064268235734169487481793673 : Nat.Prime 928664028723572539532755791024270669712337221069415613064268235734169487481793673 := by
  refine partialOrder 928664028723572539532755791024270669712337221069415613064268235734169487481793673 87540880730291751165585388617404053797118953310196014119954293282086810996799818 31587092841107430479139431183778310987751034186072 165 [2, 2, 2, 3, 13, 23, 37, 6577, 13187, 42815487097, 32036920648335256782798077] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime23 | exact ecPrime37 | exact ecPrime6577 | exact ecPrime13187 | exact ecPrime42815487097 | exact ecPrime32036920648335256782798077

public theorem primeLeaf : Nat.Prime 928664028723572539532755791024270669712337221069415613064268235734169487481793673 := ecPrime928664028723572539532755791024270669712337221069415613064268235734169487481793673

end TailCertificate.DNew.P0421F1

public theorem TailCertificate.DNew.prime_928664028723572539532755791024270669712337221069415613064268235734169487481793673 : Nat.Prime 928664028723572539532755791024270669712337221069415613064268235734169487481793673 := TailCertificate.DNew.P0421F1.primeLeaf

#print axioms TailCertificate.DNew.prime_928664028723572539532755791024270669712337221069415613064268235734169487481793673

