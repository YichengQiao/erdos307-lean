module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3691F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime1021 : Nat.Prime 1021 := by norm_num

private theorem ecPrime52763239 : Nat.Prime 52763239 := by
  refine fastPratt 52763239 3 26 [2, 3, 3, 3, 3, 11, 29, 1021] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime29 | exact ecPrime1021

private theorem ecPrime122527 : Nat.Prime 122527 := by norm_num

private theorem ecPrime320911 : Nat.Prime 320911 := by norm_num

private theorem ecPrime157281048389 : Nat.Prime 157281048389 := by
  refine fastPratt 157281048389 2 38 [2, 2, 122527, 320911] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime122527 | exact ecPrime320911

private theorem ecPrime16597315092638743943 : Nat.Prime 16597315092638743943 := by
  refine fastPratt 16597315092638743943 5 64 [2, 52763239, 157281048389] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime52763239 | exact ecPrime157281048389

public theorem primeLeaf : Nat.Prime 16597315092638743943 := ecPrime16597315092638743943

end TailCertificate.DNew.P3691F0

public theorem TailCertificate.DNew.prime_16597315092638743943 : Nat.Prime 16597315092638743943 := TailCertificate.DNew.P3691F0.primeLeaf

#print axioms TailCertificate.DNew.prime_16597315092638743943


namespace TailCertificate.DNew.P3691F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime2081 : Nat.Prime 2081 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime7517 : Nat.Prime 7517 := by norm_num

private theorem ecPrime1728911 : Nat.Prime 1728911 := by
  refine fastPratt 1728911 7 21 [2, 5, 23, 7517] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime23 | exact ecPrime7517

private theorem ecPrime8195038141 : Nat.Prime 8195038141 := by
  refine fastPratt 8195038141 2 33 [2, 2, 3, 5, 79, 1728911] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime79 | exact ecPrime1728911

private theorem ecPrime19699 : Nat.Prime 19699 := by norm_num

private theorem ecPrime131437 : Nat.Prime 131437 := by norm_num

private theorem ecPrime4731733 : Nat.Prime 4731733 := by
  refine fastPratt 4731733 5 23 [2, 2, 3, 3, 131437] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime131437

private theorem ecPrime932104083671 : Nat.Prime 932104083671 := by
  refine fastPratt 932104083671 13 40 [2, 5, 19699, 4731733] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19699 | exact ecPrime4731733

private theorem ecPrime659 : Nat.Prime 659 := by norm_num

private theorem ecPrime73651 : Nat.Prime 73651 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime409 : Nat.Prime 409 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime2307857653 : Nat.Prime 2307857653 := by
  refine fastPratt 2307857653 2 32 [2, 2, 3, 3, 53, 61, 79, 251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime53 | exact ecPrime61 | exact ecPrime79 | exact ecPrime251

private theorem ecPrime9231430613 : Nat.Prime 9231430613 := by
  refine fastPratt 9231430613 2 34 [2, 2, 2307857653] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime2307857653

private theorem ecPrime18462861227 : Nat.Prime 18462861227 := by
  refine fastPratt 18462861227 2 35 [2, 9231430613] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime9231430613

private theorem ecPrime105718343385803 : Nat.Prime 105718343385803 := by
  refine fastPratt 105718343385803 2 47 [2, 7, 409, 18462861227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime409 | exact ecPrime18462861227

private theorem ecPrime2357429709951468626722229342439138937880148569047319416211739881 : Nat.Prime 2357429709951468626722229342439138937880148569047319416211739881 := by
  refine blsCheck 2357429709951468626722229342439138937880148569047319416211739881 389215159941114343895195743183591409582857448089915732129763162 205245858641536995209080 44954549738085179060491 55961577298007019 44954549738085179060490 78 [2, 2, 2, 5, 659, 73651, 105718343385803] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime659 | exact ecPrime73651 | exact ecPrime105718343385803

private theorem ecPrime1423999442268777881027861069598587911659715900682783188066322983823165813846246825382047699 : Nat.Prime 1423999442268777881027861069598587911659715900682783188066322983823165813846246825382047699 := by
  refine fastPratt 1423999442268777881027861069598587911659715900682783188066322983823165813846246825382047699 2 300 [2, 19, 2081, 8195038141, 932104083671, 2357429709951468626722229342439138937880148569047319416211739881] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime2081 | exact ecPrime8195038141 | exact ecPrime932104083671 | exact ecPrime2357429709951468626722229342439138937880148569047319416211739881

public theorem primeLeaf : Nat.Prime 1423999442268777881027861069598587911659715900682783188066322983823165813846246825382047699 := ecPrime1423999442268777881027861069598587911659715900682783188066322983823165813846246825382047699

end TailCertificate.DNew.P3691F1

public theorem TailCertificate.DNew.prime_1423999442268777881027861069598587911659715900682783188066322983823165813846246825382047699 : Nat.Prime 1423999442268777881027861069598587911659715900682783188066322983823165813846246825382047699 := TailCertificate.DNew.P3691F1.primeLeaf

#print axioms TailCertificate.DNew.prime_1423999442268777881027861069598587911659715900682783188066322983823165813846246825382047699

