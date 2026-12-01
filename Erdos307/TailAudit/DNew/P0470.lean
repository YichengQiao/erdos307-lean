module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0470F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime491 : Nat.Prime 491 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime271 : Nat.Prime 271 := by norm_num

private theorem ecPrime16477 : Nat.Prime 16477 := by norm_num

private theorem ecPrime26791603 : Nat.Prime 26791603 := by
  refine fastPratt 26791603 2 25 [2, 3, 271, 16477] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime271 | exact ecPrime16477

private theorem ecPrime26309354147 : Nat.Prime 26309354147 := by
  refine fastPratt 26309354147 2 35 [2, 491, 26791603] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime491 | exact ecPrime26791603

private theorem ecPrime9135706076466031842334163033 : Nat.Prime 9135706076466031842334163033 := by
  refine partialOrder 9135706076466031842334163033 3065405112629086548873294807 1126671781991128 51 [2, 2, 2, 53, 101, 26309354147] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime101 | exact ecPrime26309354147

public theorem primeLeaf : Nat.Prime 9135706076466031842334163033 := ecPrime9135706076466031842334163033

end TailCertificate.DNew.P0470F0

public theorem TailCertificate.DNew.prime_9135706076466031842334163033 : Nat.Prime 9135706076466031842334163033 := TailCertificate.DNew.P0470F0.primeLeaf

#print axioms TailCertificate.DNew.prime_9135706076466031842334163033


namespace TailCertificate.DNew.P0470F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime317 : Nat.Prime 317 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime1447 : Nat.Prime 1447 := by norm_num

private theorem ecPrime607993 : Nat.Prime 607993 := by norm_num

private theorem ecPrime5278595227 : Nat.Prime 5278595227 := by
  refine fastPratt 5278595227 2 33 [2, 3, 1447, 607993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1447 | exact ecPrime607993

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime439 : Nat.Prime 439 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime25229 : Nat.Prime 25229 := by norm_num

private theorem ecPrime10293433 : Nat.Prime 10293433 := by
  refine fastPratt 10293433 5 24 [2, 2, 2, 3, 17, 25229] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime25229

private theorem ecPrime21472101239 : Nat.Prime 21472101239 := by
  refine fastPratt 21472101239 7 35 [2, 7, 149, 10293433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime149 | exact ecPrime10293433

private theorem ecPrime42944202479 : Nat.Prime 42944202479 := by
  refine fastPratt 42944202479 17 36 [2, 21472101239] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime21472101239

private theorem ecPrime699767276443214159 : Nat.Prime 699767276443214159 := by
  refine fastPratt 699767276443214159 11 60 [2, 67, 277, 439, 42944202479] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime277 | exact ecPrime439 | exact ecPrime42944202479

private theorem ecPrime12663277968195728502195640329762818043169009920463474367169460979333 : Nat.Prime 12663277968195728502195640329762818043169009920463474367169460979333 := by
  refine blsCheck 12663277968195728502195640329762818043169009920463474367169460979333 4447682826948786142760209370415022499835942865099750179096017272307 64375790363669929771364 32897965895988667680481 3055631594858352498938 32897965895988667680480 76 [2, 2, 109, 211, 699767276443214159] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime109 | exact ecPrime211 | exact ecPrime699767276443214159

private theorem ecPrime81747970705674084234279743812493925081003275204017121989203933821145109111482493258241 : Nat.Prime 81747970705674084234279743812493925081003275204017121989203933821145109111482493258241 := by
  refine fastPratt 81747970705674084234279743812493925081003275204017121989203933821145109111482493258241 3 286 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 137, 317, 5278595227, 12663277968195728502195640329762818043169009920463474367169460979333] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime137 | exact ecPrime317 | exact ecPrime5278595227 | exact ecPrime12663277968195728502195640329762818043169009920463474367169460979333

public theorem primeLeaf : Nat.Prime 81747970705674084234279743812493925081003275204017121989203933821145109111482493258241 := ecPrime81747970705674084234279743812493925081003275204017121989203933821145109111482493258241

end TailCertificate.DNew.P0470F1

public theorem TailCertificate.DNew.prime_81747970705674084234279743812493925081003275204017121989203933821145109111482493258241 : Nat.Prime 81747970705674084234279743812493925081003275204017121989203933821145109111482493258241 := TailCertificate.DNew.P0470F1.primeLeaf

#print axioms TailCertificate.DNew.prime_81747970705674084234279743812493925081003275204017121989203933821145109111482493258241

