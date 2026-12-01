module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1169F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime20233 : Nat.Prime 20233 := by norm_num

private theorem ecPrime100547 : Nat.Prime 100547 := by norm_num

private theorem ecPrime16274939609 : Nat.Prime 16274939609 := by
  refine fastPratt 16274939609 3 34 [2, 2, 2, 20233, 100547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime20233 | exact ecPrime100547

private theorem ecPrime1497294444029 : Nat.Prime 1497294444029 := by
  refine fastPratt 1497294444029 2 41 [2, 2, 23, 16274939609] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime16274939609

private theorem ecPrime332399366574439 : Nat.Prime 332399366574439 := by
  refine fastPratt 332399366574439 3 49 [2, 3, 37, 1497294444029] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime1497294444029

public theorem primeLeaf : Nat.Prime 332399366574439 := ecPrime332399366574439

end TailCertificate.DNew.P1169F0

public theorem TailCertificate.DNew.prime_332399366574439 : Nat.Prime 332399366574439 := TailCertificate.DNew.P1169F0.primeLeaf

#print axioms TailCertificate.DNew.prime_332399366574439


namespace TailCertificate.DNew.P1169F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime373 : Nat.Prime 373 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime3769 : Nat.Prime 3769 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime166052687 : Nat.Prime 166052687 := by
  refine fastPratt 166052687 5 28 [2, 23, 101, 103, 347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime101 | exact ecPrime103 | exact ecPrime347

private theorem ecPrime214041581437627 : Nat.Prime 214041581437627 := by
  refine fastPratt 214041581437627 2 48 [2, 3, 3, 19, 3769, 166052687] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime3769 | exact ecPrime166052687

private theorem ecPrime2140415814376271 : Nat.Prime 2140415814376271 := by
  refine fastPratt 2140415814376271 11 51 [2, 5, 214041581437627] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime214041581437627

private theorem ecPrime119756264814352362451 : Nat.Prime 119756264814352362451 := by
  refine fastPratt 119756264814352362451 2 67 [2, 3, 5, 5, 373, 2140415814376271] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime373 | exact ecPrime2140415814376271

public theorem primeLeaf : Nat.Prime 119756264814352362451 := ecPrime119756264814352362451

end TailCertificate.DNew.P1169F1

public theorem TailCertificate.DNew.prime_119756264814352362451 : Nat.Prime 119756264814352362451 := TailCertificate.DNew.P1169F1.primeLeaf

#print axioms TailCertificate.DNew.prime_119756264814352362451


namespace TailCertificate.DNew.P1169F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime461 : Nat.Prime 461 := by norm_num

private theorem ecPrime593 : Nat.Prime 593 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime12893 : Nat.Prime 12893 := by norm_num

private theorem ecPrime4429699583 : Nat.Prime 4429699583 := by
  refine fastPratt 4429699583 10 33 [2, 7, 11, 23, 97, 12893] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime11 | exact ecPrime23 | exact ecPrime97 | exact ecPrime12893

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime167 : Nat.Prime 167 := by norm_num

private theorem ecPrime998353 : Nat.Prime 998353 := by norm_num

private theorem ecPrime28343241671 : Nat.Prime 28343241671 := by
  refine fastPratt 28343241671 23 35 [2, 5, 17, 167, 998353] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime167 | exact ecPrime998353

private theorem ecPrime19273404336281 : Nat.Prime 19273404336281 := by
  refine fastPratt 19273404336281 3 45 [2, 2, 2, 5, 17, 28343241671] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime28343241671

private theorem ecPrime18239414657770169351573204246043852614956950549052600405266331088649423997645849 : Nat.Prime 18239414657770169351573204246043852614956950549052600405266331088649423997645849 := by
  refine blsCheck 18239414657770169351573204246043852614956950549052600405266331088649423997645849 11939850964728557458274375625755675586160774891759349311572713306144550956992287 1074916035341930410294854647608824 691915102211433274339870239713701 15785626159949 691915102211433274339870239713700 110 [2, 2, 2, 3, 19, 101, 461, 593, 4429699583, 19273404336281] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime19 | exact ecPrime101 | exact ecPrime461 | exact ecPrime593 | exact ecPrime4429699583 | exact ecPrime19273404336281

public theorem primeLeaf : Nat.Prime 18239414657770169351573204246043852614956950549052600405266331088649423997645849 := ecPrime18239414657770169351573204246043852614956950549052600405266331088649423997645849

end TailCertificate.DNew.P1169F2

public theorem TailCertificate.DNew.prime_18239414657770169351573204246043852614956950549052600405266331088649423997645849 : Nat.Prime 18239414657770169351573204246043852614956950549052600405266331088649423997645849 := TailCertificate.DNew.P1169F2.primeLeaf

#print axioms TailCertificate.DNew.prime_18239414657770169351573204246043852614956950549052600405266331088649423997645849

