module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1430F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime5113 : Nat.Prime 5113 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime823 : Nat.Prime 823 := by norm_num

private theorem ecPrime829 : Nat.Prime 829 := by norm_num

private theorem ecPrime19103477 : Nat.Prime 19103477 := by
  refine fastPratt 19103477 3 25 [2, 2, 7, 823, 829] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime823 | exact ecPrime829

private theorem ecPrime56935379567268922187338841 : Nat.Prime 56935379567268922187338841 := by
  refine blsCheck 56935379567268922187338841 54740045160794896099562583 3907043116040 2851369054451 3 2851369054450 42 [2, 2, 2, 5, 5113, 19103477] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime5113 | exact ecPrime19103477

public theorem primeLeaf : Nat.Prime 56935379567268922187338841 := ecPrime56935379567268922187338841

end TailCertificate.DNew.P1430F0

public theorem TailCertificate.DNew.prime_56935379567268922187338841 : Nat.Prime 56935379567268922187338841 := TailCertificate.DNew.P1430F0.primeLeaf

#print axioms TailCertificate.DNew.prime_56935379567268922187338841


namespace TailCertificate.DNew.P1430F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime14779 : Nat.Prime 14779 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime5573 : Nat.Prime 5573 := by norm_num

private theorem ecPrime25646947 : Nat.Prime 25646947 := by
  refine fastPratt 25646947 3 25 [2, 3, 13, 59, 5573] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime59 | exact ecPrime5573

private theorem ecPrime153881683 : Nat.Prime 153881683 := by
  refine fastPratt 153881683 2 28 [2, 3, 25646947] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime25646947

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime38867 : Nat.Prime 38867 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime2297 : Nat.Prime 2297 := by norm_num

private theorem ecPrime591377 : Nat.Prime 591377 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime719 : Nat.Prime 719 := by norm_num

private theorem ecPrime2221711 : Nat.Prime 2221711 := by
  refine fastPratt 2221711 3 22 [2, 3, 5, 103, 719] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime103 | exact ecPrime719

private theorem ecPrime30253 : Nat.Prime 30253 := by norm_num

private theorem ecPrime9438937 : Nat.Prime 9438937 := by
  refine fastPratt 9438937 10 24 [2, 2, 2, 3, 13, 30253] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime30253

private theorem ecPrime1358255872258679977678761936980341473244379104907090055598123 : Nat.Prime 1358255872258679977678761936980341473244379104907090055598123 := by
  refine blsCheck 1358255872258679977678761936980341473244379104907090055598123 259091172705000949559229588635199544682060059455403063794517 492414220360989362302035738 187321942369200200730032203 5601707 187321942369200200730032202 89 [2, 3, 43, 67, 2297, 591377, 2221711, 9438937] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime43 | exact ecPrime67 | exact ecPrime2297 | exact ecPrime591377 | exact ecPrime2221711 | exact ecPrime9438937

private theorem ecPrime389072109374765705283286044308012049139143013281023915937170657744171 : Nat.Prime 389072109374765705283286044308012049139143013281023915937170657744171 := by
  refine fastPratt 389072109374765705283286044308012049139143013281023915937170657744171 2 228 [2, 5, 11, 67, 38867, 1358255872258679977678761936980341473244379104907090055598123] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime11 | exact ecPrime67 | exact ecPrime38867 | exact ecPrime1358255872258679977678761936980341473244379104907090055598123

private theorem ecPrime606996506989318795887812612921369511768917353637279096425987013025991316199527832443 : Nat.Prime 606996506989318795887812612921369511768917353637279096425987013025991316199527832443 := by
  refine fastPratt 606996506989318795887812612921369511768917353637279096425987013025991316199527832443 2 279 [2, 7, 7, 7, 14779, 153881683, 389072109374765705283286044308012049139143013281023915937170657744171] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime14779 | exact ecPrime153881683 | exact ecPrime389072109374765705283286044308012049139143013281023915937170657744171

public theorem primeLeaf : Nat.Prime 606996506989318795887812612921369511768917353637279096425987013025991316199527832443 := ecPrime606996506989318795887812612921369511768917353637279096425987013025991316199527832443

end TailCertificate.DNew.P1430F1

public theorem TailCertificate.DNew.prime_606996506989318795887812612921369511768917353637279096425987013025991316199527832443 : Nat.Prime 606996506989318795887812612921369511768917353637279096425987013025991316199527832443 := TailCertificate.DNew.P1430F1.primeLeaf

#print axioms TailCertificate.DNew.prime_606996506989318795887812612921369511768917353637279096425987013025991316199527832443

