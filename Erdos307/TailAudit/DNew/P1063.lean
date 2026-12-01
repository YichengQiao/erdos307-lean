module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1063F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime523 : Nat.Prime 523 := by norm_num

private theorem ecPrime84649 : Nat.Prime 84649 := by norm_num

private theorem ecPrime265628563 : Nat.Prime 265628563 := by
  refine fastPratt 265628563 2 28 [2, 3, 523, 84649] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime523 | exact ecPrime84649

public theorem primeLeaf : Nat.Prime 265628563 := ecPrime265628563

end TailCertificate.DNew.P1063F0

public theorem TailCertificate.DNew.prime_265628563 : Nat.Prime 265628563 := TailCertificate.DNew.P1063F0.primeLeaf

#print axioms TailCertificate.DNew.prime_265628563


namespace TailCertificate.DNew.P1063F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime93323 : Nat.Prime 93323 := by norm_num

private theorem ecPrime16898057107685478498407 : Nat.Prime 16898057107685478498407 := by
  refine blsCheck 16898057107685478498407 1692308915024603226484 1319027282 605974299 9712 605974298 31 [2, 37, 191, 93323] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime37 | exact ecPrime191 | exact ecPrime93323

public theorem primeLeaf : Nat.Prime 16898057107685478498407 := ecPrime16898057107685478498407

end TailCertificate.DNew.P1063F1

public theorem TailCertificate.DNew.prime_16898057107685478498407 : Nat.Prime 16898057107685478498407 := TailCertificate.DNew.P1063F1.primeLeaf

#print axioms TailCertificate.DNew.prime_16898057107685478498407


namespace TailCertificate.DNew.P1063F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime919 : Nat.Prime 919 := by norm_num

private theorem ecPrime6659 : Nat.Prime 6659 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime365983 : Nat.Prime 365983 := by norm_num

private theorem ecPrime2195899 : Nat.Prime 2195899 := by
  refine fastPratt 2195899 2 22 [2, 3, 365983] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime365983

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime765313 : Nat.Prime 765313 := by norm_num

private theorem ecPrime172787777263 : Nat.Prime 172787777263 := by
  refine fastPratt 172787777263 3 38 [2, 3, 3, 3, 37, 113, 765313] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime113 | exact ecPrime765313

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime1049 : Nat.Prime 1049 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime1890299 : Nat.Prime 1890299 := by
  refine fastPratt 1890299 2 21 [2, 17, 53, 1049] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime53 | exact ecPrime1049

private theorem ecPrime4366590691 : Nat.Prime 4366590691 := by
  refine fastPratt 4366590691 2 33 [2, 3, 5, 7, 11, 1890299] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime1890299

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime26423 : Nat.Prime 26423 := by norm_num

private theorem ecPrime73751 : Nat.Prime 73751 := by norm_num

private theorem ecPrime81846352267 : Nat.Prime 81846352267 := by
  refine fastPratt 81846352267 2 37 [2, 3, 7, 26423, 73751] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime26423 | exact ecPrime73751

private theorem ecPrime91340529129973 : Nat.Prime 91340529129973 := by
  refine fastPratt 91340529129973 2 47 [2, 2, 3, 3, 31, 81846352267] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime31 | exact ecPrime81846352267

private theorem ecPrime23542281531872234484263034567203623 : Nat.Prime 23542281531872234484263034567203623 := by
  refine partialOrder 23542281531872234484263034567203623 4098304436753270131782588914486567 8737452335514957234 63 [2, 3, 107, 149, 91340529129973] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime107 | exact ecPrime149 | exact ecPrime91340529129973

private theorem ecPrime94169126127488937937052138268814493 : Nat.Prime 94169126127488937937052138268814493 := by
  refine fastPratt 94169126127488937937052138268814493 2 117 [2, 2, 23542281531872234484263034567203623] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23542281531872234484263034567203623

private theorem ecPrime66427396878113822521105155463922938159613098568999 : Nat.Prime 66427396878113822521105155463922938159613098568999 := by
  refine fastPratt 66427396878113822521105155463922938159613098568999 7 166 [2, 7, 11, 1049, 4366590691, 94169126127488937937052138268814493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime1049 | exact ecPrime4366590691 | exact ecPrime94169126127488937937052138268814493

private theorem ecPrime27220516918526041219948495137197027084670899641763050290788191137248041 : Nat.Prime 27220516918526041219948495137197027084670899641763050290788191137248041 := by
  refine fastPratt 27220516918526041219948495137197027084670899641763050290788191137248041 26 234 [2, 2, 2, 3, 3, 3, 5, 2195899, 172787777263, 66427396878113822521105155463922938159613098568999] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime2195899 | exact ecPrime172787777263 | exact ecPrime66427396878113822521105155463922938159613098568999

private theorem ecPrime17990558672270463096817942414078791273171448077955569075024860271835835342545789 : Nat.Prime 17990558672270463096817942414078791273171448077955569075024860271835835342545789 := by
  refine fastPratt 17990558672270463096817942414078791273171448077955569075024860271835835342545789 2 264 [2, 2, 3, 3, 3, 919, 6659, 27220516918526041219948495137197027084670899641763050290788191137248041] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime919 | exact ecPrime6659 | exact ecPrime27220516918526041219948495137197027084670899641763050290788191137248041

public theorem primeLeaf : Nat.Prime 17990558672270463096817942414078791273171448077955569075024860271835835342545789 := ecPrime17990558672270463096817942414078791273171448077955569075024860271835835342545789

end TailCertificate.DNew.P1063F2

public theorem TailCertificate.DNew.prime_17990558672270463096817942414078791273171448077955569075024860271835835342545789 : Nat.Prime 17990558672270463096817942414078791273171448077955569075024860271835835342545789 := TailCertificate.DNew.P1063F2.primeLeaf

#print axioms TailCertificate.DNew.prime_17990558672270463096817942414078791273171448077955569075024860271835835342545789

