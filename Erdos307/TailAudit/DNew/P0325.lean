module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0325F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime158761 : Nat.Prime 158761 := by norm_num

private theorem ecPrime503 : Nat.Prime 503 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime6449 : Nat.Prime 6449 := by norm_num

private theorem ecPrime211540099 : Nat.Prime 211540099 := by
  refine fastPratt 211540099 7 28 [2, 3, 7, 11, 71, 6449] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime71 | exact ecPrime6449

private theorem ecPrime2128093395941 : Nat.Prime 2128093395941 := by
  refine fastPratt 2128093395941 2 41 [2, 2, 5, 503, 211540099] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime503 | exact ecPrime211540099

private theorem ecPrime92735294629034376714622574268940343293032669318491 : Nat.Prime 92735294629034376714622574268940343293032669318491 := by
  refine partialOrder 92735294629034376714622574268940343293032669318491 85036131816347660860350238727731904668055020426796 699255260636052288790021610 90 [2, 5, 7, 17, 17, 263, 389, 158761, 2128093395941] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime17 | exact ecPrime263 | exact ecPrime389 | exact ecPrime158761 | exact ecPrime2128093395941

public theorem primeLeaf : Nat.Prime 92735294629034376714622574268940343293032669318491 := ecPrime92735294629034376714622574268940343293032669318491

end TailCertificate.DNew.P0325F0

public theorem TailCertificate.DNew.prime_92735294629034376714622574268940343293032669318491 : Nat.Prime 92735294629034376714622574268940343293032669318491 := TailCertificate.DNew.P0325F0.primeLeaf

#print axioms TailCertificate.DNew.prime_92735294629034376714622574268940343293032669318491


namespace TailCertificate.DNew.P0325F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime593 : Nat.Prime 593 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime1489 : Nat.Prime 1489 := by norm_num

private theorem ecPrime25673 : Nat.Prime 25673 := by norm_num

private theorem ecPrime733921 : Nat.Prime 733921 := by norm_num

private theorem ecPrime131 : Nat.Prime 131 := by norm_num

private theorem ecPrime359 : Nat.Prime 359 := by norm_num

private theorem ecPrime1697 : Nat.Prime 1697 := by norm_num

private theorem ecPrime4229 : Nat.Prime 4229 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime1291 : Nat.Prime 1291 := by norm_num

private theorem ecPrime26993 : Nat.Prime 26993 := by norm_num

private theorem ecPrime203860583551 : Nat.Prime 203860583551 := by
  refine fastPratt 203860583551 3 38 [2, 3, 3, 5, 5, 13, 1291, 26993] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime13 | exact ecPrime1291 | exact ecPrime26993

private theorem ecPrime164154220872450238495940727293653 : Nat.Prime 164154220872450238495940727293653 := by
  refine partialOrder 164154220872450238495940727293653 112601048065647222412273031146010 17556342169196313156 64 [2, 2, 3, 1697, 4229, 203860583551] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1697 | exact ecPrime4229 | exact ecPrime203860583551

private theorem ecPrime30880035413641849064902385855572827749 : Nat.Prime 30880035413641849064902385855572827749 := by
  refine fastPratt 30880035413641849064902385855572827749 2 125 [2, 2, 131, 359, 164154220872450238495940727293653] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime131 | exact ecPrime359 | exact ecPrime164154220872450238495940727293653

private theorem ecPrime10266366713606875280565578407114867206180720687016294051 : Nat.Prime 10266366713606875280565578407114867206180720687016294051 := by
  refine fastPratt 10266366713606875280565578407114867206180720687016294051 2 183 [2, 3, 5, 5, 79, 1489, 25673, 733921, 30880035413641849064902385855572827749] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime79 | exact ecPrime1489 | exact ecPrime25673 | exact ecPrime733921 | exact ecPrime30880035413641849064902385855572827749

private theorem ecPrime1181063359466762146026825271111308553133442469275728500215143 : Nat.Prime 1181063359466762146026825271111308553133442469275728500215143 := by
  refine fastPratt 1181063359466762146026825271111308553133442469275728500215143 5 200 [2, 97, 593, 10266366713606875280565578407114867206180720687016294051] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime593 | exact ecPrime10266366713606875280565578407114867206180720687016294051

public theorem primeLeaf : Nat.Prime 1181063359466762146026825271111308553133442469275728500215143 := ecPrime1181063359466762146026825271111308553133442469275728500215143

end TailCertificate.DNew.P0325F1

public theorem TailCertificate.DNew.prime_1181063359466762146026825271111308553133442469275728500215143 : Nat.Prime 1181063359466762146026825271111308553133442469275728500215143 := TailCertificate.DNew.P0325F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1181063359466762146026825271111308553133442469275728500215143

