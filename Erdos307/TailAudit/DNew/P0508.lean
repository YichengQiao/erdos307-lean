module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0508F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime3371 : Nat.Prime 3371 := by norm_num

private theorem ecPrime2090021 : Nat.Prime 2090021 := by
  refine fastPratt 2090021 2 21 [2, 2, 5, 31, 3371] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime3371

private theorem ecPrime12540127 : Nat.Prime 12540127 := by
  refine fastPratt 12540127 3 24 [2, 3, 2090021] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2090021

public theorem primeLeaf : Nat.Prime 12540127 := ecPrime12540127

end TailCertificate.DNew.P0508F0

public theorem TailCertificate.DNew.prime_12540127 : Nat.Prime 12540127 := TailCertificate.DNew.P0508F0.primeLeaf

#print axioms TailCertificate.DNew.prime_12540127


namespace TailCertificate.DNew.P0508F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime6563 : Nat.Prime 6563 := by norm_num

private theorem ecPrime1312601 : Nat.Prime 1312601 := by
  refine fastPratt 1312601 3 21 [2, 2, 2, 5, 5, 6563] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime6563

private theorem ecPrime86631667 : Nat.Prime 86631667 := by
  refine fastPratt 86631667 3 27 [2, 3, 11, 1312601] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime1312601

public theorem primeLeaf : Nat.Prime 86631667 := ecPrime86631667

end TailCertificate.DNew.P0508F1

public theorem TailCertificate.DNew.prime_86631667 : Nat.Prime 86631667 := TailCertificate.DNew.P0508F1.primeLeaf

#print axioms TailCertificate.DNew.prime_86631667


namespace TailCertificate.DNew.P0508F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime331 : Nat.Prime 331 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime9349427 : Nat.Prime 9349427 := by
  refine fastPratt 9349427 2 24 [2, 29, 331, 487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime331 | exact ecPrime487

private theorem ecPrime25808401375903 : Nat.Prime 25808401375903 := by
  refine fastPratt 25808401375903 5 45 [2, 3, 3, 3, 17, 31, 97, 9349427] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime31 | exact ecPrime97 | exact ecPrime9349427

public theorem primeLeaf : Nat.Prime 25808401375903 := ecPrime25808401375903

end TailCertificate.DNew.P0508F2

public theorem TailCertificate.DNew.prime_25808401375903 : Nat.Prime 25808401375903 := TailCertificate.DNew.P0508F2.primeLeaf

#print axioms TailCertificate.DNew.prime_25808401375903


namespace TailCertificate.DNew.P0508F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime11821 : Nat.Prime 11821 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime45631 : Nat.Prime 45631 := by norm_num

private theorem ecPrime16338179551 : Nat.Prime 16338179551 := by
  refine fastPratt 16338179551 6 34 [2, 3, 5, 5, 7, 11, 31, 45631] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime31 | exact ecPrime45631

private theorem ecPrime12212656879112588643035443083002683 : Nat.Prime 12212656879112588643035443083002683 := by
  refine partialOrder 12212656879112588643035443083002683 12088254671849414757700655018070188 214351666284706622802 68 [2, 3, 3, 3, 3, 13, 17, 31, 11821, 16338179551] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime17 | exact ecPrime31 | exact ecPrime11821 | exact ecPrime16338179551

public theorem primeLeaf : Nat.Prime 12212656879112588643035443083002683 := ecPrime12212656879112588643035443083002683

end TailCertificate.DNew.P0508F3

public theorem TailCertificate.DNew.prime_12212656879112588643035443083002683 : Nat.Prime 12212656879112588643035443083002683 := TailCertificate.DNew.P0508F3.primeLeaf

#print axioms TailCertificate.DNew.prime_12212656879112588643035443083002683


namespace TailCertificate.DNew.P0508F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime34283 : Nat.Prime 34283 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime587 : Nat.Prime 587 := by norm_num

private theorem ecPrime2273 : Nat.Prime 2273 := by norm_num

private theorem ecPrime541705907 : Nat.Prime 541705907 := by
  refine fastPratt 541705907 2 30 [2, 7, 29, 587, 2273] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime29 | exact ecPrime587 | exact ecPrime2273

private theorem ecPrime23835059909 : Nat.Prime 23835059909 := by
  refine fastPratt 23835059909 2 35 [2, 2, 11, 541705907] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime541705907

private theorem ecPrime89793246469423331543245782232344080553993569621 : Nat.Prime 89793246469423331543245782232344080553993569621 := by
  refine blsCheck 89793246469423331543245782232344080553993569621 71752491556867450465865908151527708599172074085 310512196366893860 180305809116305797 931293018842 180305809116305796 59 [2, 2, 5, 19, 34283, 23835059909] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime34283 | exact ecPrime23835059909

public theorem primeLeaf : Nat.Prime 89793246469423331543245782232344080553993569621 := ecPrime89793246469423331543245782232344080553993569621

end TailCertificate.DNew.P0508F4

public theorem TailCertificate.DNew.prime_89793246469423331543245782232344080553993569621 : Nat.Prime 89793246469423331543245782232344080553993569621 := TailCertificate.DNew.P0508F4.primeLeaf

#print axioms TailCertificate.DNew.prime_89793246469423331543245782232344080553993569621

