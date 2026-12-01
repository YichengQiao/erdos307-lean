module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2785F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime10433 : Nat.Prime 10433 := by norm_num

private theorem ecPrime8096009 : Nat.Prime 8096009 := by
  refine fastPratt 8096009 3 23 [2, 2, 2, 97, 10433] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime10433

private theorem ecPrime257 : Nat.Prime 257 := by norm_num

private theorem ecPrime542401 : Nat.Prime 542401 := by norm_num

private theorem ecPrime1115176457 : Nat.Prime 1115176457 := by
  refine fastPratt 1115176457 3 31 [2, 2, 2, 257, 542401] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime257 | exact ecPrime542401

private theorem ecPrime116905564635290319555088217 : Nat.Prime 116905564635290319555088217 := by
  refine partialOrder 116905564635290319555088217 5170914292335200835115992 72227829059680904 57 [2, 2, 2, 8096009, 1115176457] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime8096009 | exact ecPrime1115176457

public theorem primeLeaf : Nat.Prime 116905564635290319555088217 := ecPrime116905564635290319555088217

end TailCertificate.DNew.P2785F0

public theorem TailCertificate.DNew.prime_116905564635290319555088217 : Nat.Prime 116905564635290319555088217 := TailCertificate.DNew.P2785F0.primeLeaf

#print axioms TailCertificate.DNew.prime_116905564635290319555088217


namespace TailCertificate.DNew.P2785F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime45343 : Nat.Prime 45343 := by norm_num

private theorem ecPrime670622971 : Nat.Prime 670622971 := by
  refine fastPratt 670622971 2 30 [2, 3, 5, 17, 29, 45343] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime29 | exact ecPrime45343

private theorem ecPrime71086034927 : Nat.Prime 71086034927 := by
  refine fastPratt 71086034927 5 37 [2, 53, 670622971] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime53 | exact ecPrime670622971

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime487 : Nat.Prime 487 := by norm_num

private theorem ecPrime479 : Nat.Prime 479 := by norm_num

private theorem ecPrime27773 : Nat.Prime 27773 := by norm_num

private theorem ecPrime212852273 : Nat.Prime 212852273 := by
  refine fastPratt 212852273 3 28 [2, 2, 2, 2, 479, 27773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime479 | exact ecPrime27773

private theorem ecPrime36280669932851 : Nat.Prime 36280669932851 := by
  refine fastPratt 36280669932851 2 46 [2, 5, 5, 7, 487, 212852273] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime487 | exact ecPrime212852273

private theorem ecPrime179107 : Nat.Prime 179107 := by norm_num

private theorem ecPrime907 : Nat.Prime 907 := by norm_num

private theorem ecPrime1709 : Nat.Prime 1709 := by norm_num

private theorem ecPrime3100127 : Nat.Prime 3100127 := by
  refine fastPratt 3100127 5 22 [2, 907, 1709] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime907 | exact ecPrime1709

private theorem ecPrime173607113 : Nat.Prime 173607113 := by
  refine fastPratt 173607113 3 28 [2, 2, 2, 7, 3100127] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime3100127

private theorem ecPrime601 : Nat.Prime 601 := by norm_num

private theorem ecPrime2129 : Nat.Prime 2129 := by norm_num

private theorem ecPrime256187 : Nat.Prime 256187 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime864781 : Nat.Prime 864781 := by norm_num

private theorem ecPrime844026257 : Nat.Prime 844026257 := by
  refine fastPratt 844026257 3 30 [2, 2, 2, 2, 61, 864781] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime61 | exact ecPrime864781

private theorem ecPrime14392059575017345299931223803975087708964952043 : Nat.Prime 14392059575017345299931223803975087708964952043 := by
  refine blsCheck 14392059575017345299931223803975087708964952043 1399976914626356963239576259382555201348444246 1660024238216225101266 1142244180290354061185 5222 1142244180290354061184 71 [2, 3, 601, 2129, 256187, 844026257] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime601 | exact ecPrime2129 | exact ecPrime256187 | exact ecPrime844026257

private theorem ecPrime5370123441065284699195543807738708602394487680380330020638957 : Nat.Prime 5370123441065284699195543807738708602394487680380330020638957 := by
  refine fastPratt 5370123441065284699195543807738708602394487680380330020638957 6 202 [2, 2, 3, 179107, 173607113, 14392059575017345299931223803975087708964952043] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime179107 | exact ecPrime173607113 | exact ecPrime14392059575017345299931223803975087708964952043

private theorem ecPrime4985932078644587766338837747804346523947519163476906372742696335828129539343996552224041 : Nat.Prime 4985932078644587766338837747804346523947519163476906372742696335828129539343996552224041 := by
  refine fastPratt 4985932078644587766338837747804346523947519163476906372742696335828129539343996552224041 17 292 [2, 2, 2, 3, 3, 5, 71086034927, 36280669932851, 5370123441065284699195543807738708602394487680380330020638957] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime71086034927 | exact ecPrime36280669932851 | exact ecPrime5370123441065284699195543807738708602394487680380330020638957

public theorem primeLeaf : Nat.Prime 4985932078644587766338837747804346523947519163476906372742696335828129539343996552224041 := ecPrime4985932078644587766338837747804346523947519163476906372742696335828129539343996552224041

end TailCertificate.DNew.P2785F1

public theorem TailCertificate.DNew.prime_4985932078644587766338837747804346523947519163476906372742696335828129539343996552224041 : Nat.Prime 4985932078644587766338837747804346523947519163476906372742696335828129539343996552224041 := TailCertificate.DNew.P2785F1.primeLeaf

#print axioms TailCertificate.DNew.prime_4985932078644587766338837747804346523947519163476906372742696335828129539343996552224041

