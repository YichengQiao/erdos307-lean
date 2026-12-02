module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.WF2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839.P0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime22027 : Nat.Prime 22027 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5669 : Nat.Prime 5669 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime51829 : Nat.Prime 51829 := by norm_num

private theorem ecPrime1140239 : Nat.Prime 1140239 := by
  refine fastPratt 1140239 7 21 [2, 11, 51829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime51829

private theorem ecPrime15963347 : Nat.Prime 15963347 := by
  refine fastPratt 15963347 2 24 [2, 7, 1140239] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime1140239

private theorem ecPrime383120329 : Nat.Prime 383120329 := by
  refine fastPratt 383120329 13 29 [2, 2, 2, 3, 15963347] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime15963347

private theorem ecPrime26062909741213 : Nat.Prime 26062909741213 := by
  refine fastPratt 26062909741213 2 45 [2, 2, 3, 5669, 383120329] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5669 | exact ecPrime383120329

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime863 : Nat.Prime 863 := by norm_num

private theorem ecPrime5791 : Nat.Prime 5791 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime1307 : Nat.Prime 1307 := by norm_num

private theorem ecPrime157760129 : Nat.Prime 157760129 := by
  refine fastPratt 157760129 3 28 [2, 2, 2, 2, 2, 2, 2, 23, 41, 1307] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime41 | exact ecPrime1307

private theorem ecPrime97764976120057469 : Nat.Prime 97764976120057469 := by
  refine fastPratt 97764976120057469 2 57 [2, 2, 31, 863, 5791, 157760129] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime31 | exact ecPrime863 | exact ecPrime5791 | exact ecPrime157760129

private theorem ecPrime2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839 : Nat.Prime 2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839 := by
  refine blsCheck 2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839 1888162871769307743730351495187591753897847871912010491821304606748885140957372310082984591000889015 112251343079049014619759469675042438 98112198842111764866758693936055471 233088913839765449458071231535 98112198842111764866758693936055470 117 [2, 22027, 26062909741213, 97764976120057469] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime22027 | exact ecPrime26062909741213 | exact ecPrime97764976120057469

public theorem primeLeaf : Nat.Prime 2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839 := ecPrime2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839

end TailCertificate.WF2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839.P0

public theorem TailCertificate.WF2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839.prime_2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839 : Nat.Prime 2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839 := TailCertificate.WF2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839.P0.primeLeaf

#print axioms TailCertificate.WF2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839.prime_2937005164118466905836442742091515922726364128181712742210295473126476240031542017208820681465398839

