module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0121F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime83 : Nat.Prime 83 := by norm_num

private theorem ecPrime5113 : Nat.Prime 5113 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime2347 : Nat.Prime 2347 := by norm_num

private theorem ecPrime4351339 : Nat.Prime 4351339 := by
  refine fastPratt 4351339 3 23 [2, 3, 3, 103, 2347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime103 | exact ecPrime2347

private theorem ecPrime7319776785443179 : Nat.Prime 7319776785443179 := by
  refine fastPratt 7319776785443179 7 53 [2, 3, 7, 7, 23, 47, 67, 79, 4351339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime23 | exact ecPrime47 | exact ecPrime67 | exact ecPrime79 | exact ecPrime4351339

private theorem ecPrime6212719104859181721683 : Nat.Prime 6212719104859181721683 := by
  refine fastPratt 6212719104859181721683 2 73 [2, 83, 5113, 7319776785443179] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime83 | exact ecPrime5113 | exact ecPrime7319776785443179

public theorem primeLeaf : Nat.Prime 6212719104859181721683 := ecPrime6212719104859181721683

end TailCertificate.DNew.P0121F0

public theorem TailCertificate.DNew.prime_6212719104859181721683 : Nat.Prime 6212719104859181721683 := TailCertificate.DNew.P0121F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6212719104859181721683


namespace TailCertificate.DNew.P0121F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime138053 : Nat.Prime 138053 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime641 : Nat.Prime 641 := by norm_num

private theorem ecPrime216156739 : Nat.Prime 216156739 := by
  refine fastPratt 216156739 2 28 [2, 3, 7, 7, 31, 37, 641] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime31 | exact ecPrime37 | exact ecPrime641

private theorem ecPrime125111780227786673893825831 : Nat.Prime 125111780227786673893825831 := by
  refine partialOrder 125111780227786673893825831 3703712685649692619739941 17009419184825190 54 [2, 3, 5, 19, 138053, 216156739] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime138053 | exact ecPrime216156739

public theorem primeLeaf : Nat.Prime 125111780227786673893825831 := ecPrime125111780227786673893825831

end TailCertificate.DNew.P0121F1

public theorem TailCertificate.DNew.prime_125111780227786673893825831 : Nat.Prime 125111780227786673893825831 := TailCertificate.DNew.P0121F1.primeLeaf

#print axioms TailCertificate.DNew.prime_125111780227786673893825831


namespace TailCertificate.DNew.P0121F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime27743 : Nat.Prime 27743 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime220333 : Nat.Prime 220333 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime62311 : Nat.Prime 62311 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime8677 : Nat.Prime 8677 := by norm_num

private theorem ecPrime435741587 : Nat.Prime 435741587 := by
  refine fastPratt 435741587 5 29 [2, 7, 17, 211, 8677] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime17 | exact ecPrime211 | exact ecPrime8677

private theorem ecPrime2443634462480131 : Nat.Prime 2443634462480131 := by
  refine fastPratt 2443634462480131 2 52 [2, 3, 3, 5, 62311, 435741587] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime62311 | exact ecPrime435741587

private theorem ecPrime906620819692027959986694942234047483057643171608010353 : Nat.Prime 906620819692027959986694942234047483057643171608010353 := by
  refine blsCheck 906620819692027959986694942234047483057643171608010353 492769272893242146575214073833980881018565707597202848 38567622366733737089922736 19621879094253576539361733 609 19621879094253576539361732 85 [2, 2, 2, 2, 11, 11, 37, 220333, 2443634462480131] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime37 | exact ecPrime220333 | exact ecPrime2443634462480131

private theorem ecPrime116807659224924786786522116421461788773542295304073269000907677 : Nat.Prime 116807659224924786786522116421461788773542295304073269000907677 := by
  refine fastPratt 116807659224924786786522116421461788773542295304073269000907677 5 207 [2, 2, 3, 3, 3, 43, 27743, 906620819692027959986694942234047483057643171608010353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime27743 | exact ecPrime906620819692027959986694942234047483057643171608010353

public theorem primeLeaf : Nat.Prime 116807659224924786786522116421461788773542295304073269000907677 := ecPrime116807659224924786786522116421461788773542295304073269000907677

end TailCertificate.DNew.P0121F2

public theorem TailCertificate.DNew.prime_116807659224924786786522116421461788773542295304073269000907677 : Nat.Prime 116807659224924786786522116421461788773542295304073269000907677 := TailCertificate.DNew.P0121F2.primeLeaf

#print axioms TailCertificate.DNew.prime_116807659224924786786522116421461788773542295304073269000907677

