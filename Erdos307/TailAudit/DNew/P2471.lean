module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2471F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime5261 : Nat.Prime 5261 := by norm_num

private theorem ecPrime8880569 : Nat.Prime 8880569 := by
  refine fastPratt 8880569 3 24 [2, 2, 2, 211, 5261] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime211 | exact ecPrime5261

private theorem ecPrime12113096117 : Nat.Prime 12113096117 := by
  refine fastPratt 12113096117 2 34 [2, 2, 11, 31, 8880569] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime31 | exact ecPrime8880569

public theorem primeLeaf : Nat.Prime 12113096117 := ecPrime12113096117

end TailCertificate.DNew.P2471F0

public theorem TailCertificate.DNew.prime_12113096117 : Nat.Prime 12113096117 := TailCertificate.DNew.P2471F0.primeLeaf

#print axioms TailCertificate.DNew.prime_12113096117


namespace TailCertificate.DNew.P2471F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime773 : Nat.Prime 773 := by norm_num

private theorem ecPrime941 : Nat.Prime 941 := by norm_num

private theorem ecPrime467017 : Nat.Prime 467017 := by norm_num

private theorem ecPrime61509286059867017783 : Nat.Prime 61509286059867017783 := by
  refine partialOrder 61509286059867017783 40885390011269925958 679409793362 40 [2, 773, 941, 467017] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime773 | exact ecPrime941 | exact ecPrime467017

public theorem primeLeaf : Nat.Prime 61509286059867017783 := ecPrime61509286059867017783

end TailCertificate.DNew.P2471F1

public theorem TailCertificate.DNew.prime_61509286059867017783 : Nat.Prime 61509286059867017783 := TailCertificate.DNew.P2471F1.primeLeaf

#print axioms TailCertificate.DNew.prime_61509286059867017783


namespace TailCertificate.DNew.P2471F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime97157 : Nat.Prime 97157 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime63347 : Nat.Prime 63347 := by norm_num

private theorem ecPrime3040657 : Nat.Prime 3040657 := by
  refine fastPratt 3040657 5 22 [2, 2, 2, 2, 3, 63347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime63347

private theorem ecPrime32496322336391 : Nat.Prime 32496322336391 := by
  refine fastPratt 32496322336391 7 45 [2, 5, 11, 97157, 3040657] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime97157 | exact ecPrime3040657

private theorem ecPrime65472290390467131161 : Nat.Prime 65472290390467131161 := by
  refine fastPratt 65472290390467131161 3 66 [2, 2, 2, 5, 11, 19, 241, 32496322336391] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime19 | exact ecPrime241 | exact ecPrime32496322336391

public theorem primeLeaf : Nat.Prime 65472290390467131161 := ecPrime65472290390467131161

end TailCertificate.DNew.P2471F2

public theorem TailCertificate.DNew.prime_65472290390467131161 : Nat.Prime 65472290390467131161 := TailCertificate.DNew.P2471F2.primeLeaf

#print axioms TailCertificate.DNew.prime_65472290390467131161


namespace TailCertificate.DNew.P2471F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime776987 : Nat.Prime 776987 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime48259 : Nat.Prime 48259 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime5783 : Nat.Prime 5783 := by norm_num

private theorem ecPrime6627319 : Nat.Prime 6627319 := by
  refine fastPratt 6627319 6 23 [2, 3, 191, 5783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime191 | exact ecPrime5783

private theorem ecPrime28144845310649 : Nat.Prime 28144845310649 := by
  refine fastPratt 28144845310649 3 45 [2, 2, 2, 11, 48259, 6627319] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime48259 | exact ecPrime6627319

private theorem ecPrime2547641578618859828368892155356852637166435296437163 : Nat.Prime 2547641578618859828368892155356852637166435296437163 := by
  refine partialOrder 2547641578618859828368892155356852637166435296437163 768432258207659488478490118411518392422306927785188 5584704674352911177726987334 93 [2, 3, 3, 3, 31, 373, 409, 776987, 28144845310649] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime373 | exact ecPrime409 | exact ecPrime776987 | exact ecPrime28144845310649

private theorem ecPrime321002838905976338374480411574963432282970847351082539 : Nat.Prime 321002838905976338374480411574963432282970847351082539 := by
  refine fastPratt 321002838905976338374480411574963432282970847351082539 2 178 [2, 3, 3, 7, 2547641578618859828368892155356852637166435296437163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime2547641578618859828368892155356852637166435296437163

public theorem primeLeaf : Nat.Prime 321002838905976338374480411574963432282970847351082539 := ecPrime321002838905976338374480411574963432282970847351082539

end TailCertificate.DNew.P2471F3

public theorem TailCertificate.DNew.prime_321002838905976338374480411574963432282970847351082539 : Nat.Prime 321002838905976338374480411574963432282970847351082539 := TailCertificate.DNew.P2471F3.primeLeaf

#print axioms TailCertificate.DNew.prime_321002838905976338374480411574963432282970847351082539

