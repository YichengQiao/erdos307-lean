module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1519F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime1171 : Nat.Prime 1171 := by norm_num

private theorem ecPrime57870821 : Nat.Prime 57870821 := by
  refine fastPratt 57870821 11 26 [2, 2, 5, 7, 353, 1171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime353 | exact ecPrime1171

private theorem ecPrime115741643 : Nat.Prime 115741643 := by
  refine fastPratt 115741643 2 27 [2, 57870821] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime57870821

public theorem primeLeaf : Nat.Prime 115741643 := ecPrime115741643

end TailCertificate.DNew.P1519F0

public theorem TailCertificate.DNew.prime_115741643 : Nat.Prime 115741643 := TailCertificate.DNew.P1519F0.primeLeaf

#print axioms TailCertificate.DNew.prime_115741643


namespace TailCertificate.DNew.P1519F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime1013 : Nat.Prime 1013 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime2699 : Nat.Prime 2699 := by norm_num

private theorem ecPrime337223857 : Nat.Prime 337223857 := by
  refine fastPratt 337223857 10 29 [2, 2, 2, 2, 3, 19, 137, 2699] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime137 | exact ecPrime2699

private theorem ecPrime163743760882318999367861 : Nat.Prime 163743760882318999367861 := by
  refine partialOrder 163743760882318999367861 38270083247882538580996 47825087399740 46 [2, 2, 5, 7, 1013, 337223857] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime1013 | exact ecPrime337223857

public theorem primeLeaf : Nat.Prime 163743760882318999367861 := ecPrime163743760882318999367861

end TailCertificate.DNew.P1519F1

public theorem TailCertificate.DNew.prime_163743760882318999367861 : Nat.Prime 163743760882318999367861 := TailCertificate.DNew.P1519F1.primeLeaf

#print axioms TailCertificate.DNew.prime_163743760882318999367861


namespace TailCertificate.DNew.P1519F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime184333 : Nat.Prime 184333 := by norm_num

private theorem ecPrime22857293 : Nat.Prime 22857293 := by
  refine fastPratt 22857293 2 25 [2, 2, 31, 184333] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime184333

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime2617 : Nat.Prime 2617 := by norm_num

private theorem ecPrime19949 : Nat.Prime 19949 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime9786181 : Nat.Prime 9786181 := by
  refine fastPratt 9786181 6 24 [2, 2, 3, 5, 211, 773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime211 | exact ecPrime773

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime458993 : Nat.Prime 458993 := by norm_num

private theorem ecPrime1732239583 : Nat.Prime 1732239583 := by
  refine fastPratt 1732239583 3 31 [2, 3, 17, 37, 458993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime37 | exact ecPrime458993

private theorem ecPrime67808040378410093 : Nat.Prime 67808040378410093 := by
  refine fastPratt 67808040378410093 2 56 [2, 2, 9786181, 1732239583] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime9786181 | exact ecPrime1732239583

private theorem ecPrime615963949396459027346337007 : Nat.Prime 615963949396459027346337007 := by
  refine fastPratt 615963949396459027346337007 3 89 [2, 3, 29, 2617, 19949, 67808040378410093] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime2617 | exact ecPrime19949 | exact ecPrime67808040378410093

private theorem ecPrime112634147750336297204401899565936409 : Nat.Prime 112634147750336297204401899565936409 := by
  refine fastPratt 112634147750336297204401899565936409 3 117 [2, 2, 2, 22857293, 615963949396459027346337007] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime22857293 | exact ecPrime615963949396459027346337007

public theorem primeLeaf : Nat.Prime 112634147750336297204401899565936409 := ecPrime112634147750336297204401899565936409

end TailCertificate.DNew.P1519F2

public theorem TailCertificate.DNew.prime_112634147750336297204401899565936409 : Nat.Prime 112634147750336297204401899565936409 := TailCertificate.DNew.P1519F2.primeLeaf

#print axioms TailCertificate.DNew.prime_112634147750336297204401899565936409


namespace TailCertificate.DNew.P1519F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime1181 : Nat.Prime 1181 := by norm_num

private theorem ecPrime2579 : Nat.Prime 2579 := by norm_num

private theorem ecPrime17183 : Nat.Prime 17183 := by norm_num

private theorem ecPrime517602686106131 : Nat.Prime 517602686106131 := by
  refine fastPratt 517602686106131 2 49 [2, 5, 23, 43, 1181, 2579, 17183] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime43 | exact ecPrime1181 | exact ecPrime2579 | exact ecPrime17183

private theorem ecPrime9316848349910359 : Nat.Prime 9316848349910359 := by
  refine fastPratt 9316848349910359 3 54 [2, 3, 3, 517602686106131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime517602686106131

private theorem ecPrime8628229388197459191088185092457898810691 : Nat.Prime 8628229388197459191088185092457898810691 := by
  refine blsCheck 8628229388197459191088185092457898810691 816457440444474130144877019145515739673 1024853318490139490 844401236647238021 8214 844401236647238020 60 [2, 5, 11, 9316848349910359] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime9316848349910359

private theorem ecPrime6781788299123202924195313482671908465203127 : Nat.Prime 6781788299123202924195313482671908465203127 := by
  refine fastPratt 6781788299123202924195313482671908465203127 3 143 [2, 3, 131, 8628229388197459191088185092457898810691] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime131 | exact ecPrime8628229388197459191088185092457898810691

public theorem primeLeaf : Nat.Prime 6781788299123202924195313482671908465203127 := ecPrime6781788299123202924195313482671908465203127

end TailCertificate.DNew.P1519F3

public theorem TailCertificate.DNew.prime_6781788299123202924195313482671908465203127 : Nat.Prime 6781788299123202924195313482671908465203127 := TailCertificate.DNew.P1519F3.primeLeaf

#print axioms TailCertificate.DNew.prime_6781788299123202924195313482671908465203127

