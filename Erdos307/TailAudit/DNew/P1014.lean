module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1014F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime54443 : Nat.Prime 54443 := by norm_num

public theorem primeLeaf : Nat.Prime 54443 := ecPrime54443

end TailCertificate.DNew.P1014F0

public theorem TailCertificate.DNew.prime_54443 : Nat.Prime 54443 := TailCertificate.DNew.P1014F0.primeLeaf

#print axioms TailCertificate.DNew.prime_54443


namespace TailCertificate.DNew.P1014F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime457 : Nat.Prime 457 := by norm_num

private theorem ecPrime929 : Nat.Prime 929 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime81743341 : Nat.Prime 81743341 := by
  refine fastPratt 81743341 2 27 [2, 2, 3, 5, 7, 41, 47, 101] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime41 | exact ecPrime47 | exact ecPrime101

private theorem ecPrime14367613589751223 : Nat.Prime 14367613589751223 := by
  refine fastPratt 14367613589751223 3 54 [2, 3, 3, 23, 457, 929, 81743341] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime23 | exact ecPrime457 | exact ecPrime929 | exact ecPrime81743341

private theorem ecPrime747115906667063597 : Nat.Prime 747115906667063597 := by
  refine fastPratt 747115906667063597 2 60 [2, 2, 13, 14367613589751223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime14367613589751223

public theorem primeLeaf : Nat.Prime 747115906667063597 := ecPrime747115906667063597

end TailCertificate.DNew.P1014F1

public theorem TailCertificate.DNew.prime_747115906667063597 : Nat.Prime 747115906667063597 := TailCertificate.DNew.P1014F1.primeLeaf

#print axioms TailCertificate.DNew.prime_747115906667063597


namespace TailCertificate.DNew.P1014F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime16097 : Nat.Prime 16097 := by norm_num

private theorem ecPrime1255567 : Nat.Prime 1255567 := by
  refine fastPratt 1255567 6 21 [2, 3, 13, 16097] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime16097

private theorem ecPrime702949503227610382726217 : Nat.Prime 702949503227610382726217 := by
  refine blsCheck 702949503227610382726217 54674599082317391311148 1697526584 781021903 243944 781021902 31 [2, 2, 2, 13, 13, 1255567] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime1255567

public theorem primeLeaf : Nat.Prime 702949503227610382726217 := ecPrime702949503227610382726217

end TailCertificate.DNew.P1014F2

public theorem TailCertificate.DNew.prime_702949503227610382726217 : Nat.Prime 702949503227610382726217 := TailCertificate.DNew.P1014F2.primeLeaf

#print axioms TailCertificate.DNew.prime_702949503227610382726217


namespace TailCertificate.DNew.P1014F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime38273 : Nat.Prime 38273 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime135841 : Nat.Prime 135841 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime4987 : Nat.Prime 4987 := by norm_num

private theorem ecPrime2173923067 : Nat.Prime 2173923067 := by
  refine fastPratt 2173923067 2 32 [2, 3, 7, 97, 107, 4987] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime97 | exact ecPrime107 | exact ecPrime4987

private theorem ecPrime15946625700594739 : Nat.Prime 15946625700594739 := by
  refine fastPratt 15946625700594739 2 54 [2, 3, 3, 3, 135841, 2173923067] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime135841 | exact ecPrime2173923067

private theorem ecPrime15088272215899334487209407965138451128748567890059 : Nat.Prime 15088272215899334487209407965138451128748567890059 := by
  refine blsCheck 15088272215899334487209407965138451128748567890059 13648251176138408073737629258725858221020233300896 28480673501262203854 26971526058075591377 18601115975 26971526058075591376 65 [2, 19, 47, 15946625700594739] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime47 | exact ecPrime15946625700594739

private theorem ecPrime965720387393566779475255871009907785825409255828047387898241 : Nat.Prime 965720387393566779475255871009907785825409255828047387898241 := by
  refine fastPratt 965720387393566779475255871009907785825409255828047387898241 7 200 [2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 67, 38273, 15088272215899334487209407965138451128748567890059] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime67 | exact ecPrime38273 | exact ecPrime15088272215899334487209407965138451128748567890059

public theorem primeLeaf : Nat.Prime 965720387393566779475255871009907785825409255828047387898241 := ecPrime965720387393566779475255871009907785825409255828047387898241

end TailCertificate.DNew.P1014F3

public theorem TailCertificate.DNew.prime_965720387393566779475255871009907785825409255828047387898241 : Nat.Prime 965720387393566779475255871009907785825409255828047387898241 := TailCertificate.DNew.P1014F3.primeLeaf

#print axioms TailCertificate.DNew.prime_965720387393566779475255871009907785825409255828047387898241

