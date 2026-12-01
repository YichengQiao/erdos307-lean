module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2306F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime6211 : Nat.Prime 6211 := by norm_num

public theorem primeLeaf : Nat.Prime 6211 := ecPrime6211

end TailCertificate.DNew.P2306F0

public theorem TailCertificate.DNew.prime_6211 : Nat.Prime 6211 := TailCertificate.DNew.P2306F0.primeLeaf

#print axioms TailCertificate.DNew.prime_6211


namespace TailCertificate.DNew.P2306F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime1819747 : Nat.Prime 1819747 := by
  refine fastPratt 1819747 2 21 [2, 3, 3, 3, 3, 47, 239] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime47 | exact ecPrime239

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime3037 : Nat.Prime 3037 := by norm_num

private theorem ecPrime163 : Nat.Prime 163 := by norm_num

private theorem ecPrime4201 : Nat.Prime 4201 := by norm_num

private theorem ecPrime513572251 : Nat.Prime 513572251 := by
  refine fastPratt 513572251 3 29 [2, 3, 5, 5, 5, 163, 4201] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime163 | exact ecPrime4201

private theorem ecPrime202763460417311 : Nat.Prime 202763460417311 := by
  refine fastPratt 202763460417311 29 48 [2, 5, 13, 3037, 513572251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime13 | exact ecPrime3037 | exact ecPrime513572251

private theorem ecPrime2213869192824122641903 : Nat.Prime 2213869192824122641903 := by
  refine fastPratt 2213869192824122641903 5 71 [2, 3, 1819747, 202763460417311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1819747 | exact ecPrime202763460417311

public theorem primeLeaf : Nat.Prime 2213869192824122641903 := ecPrime2213869192824122641903

end TailCertificate.DNew.P2306F1

public theorem TailCertificate.DNew.prime_2213869192824122641903 : Nat.Prime 2213869192824122641903 := TailCertificate.DNew.P2306F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2213869192824122641903


namespace TailCertificate.DNew.P2306F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime547 : Nat.Prime 547 := by norm_num

private theorem ecPrime5326687 : Nat.Prime 5326687 := by
  refine fastPratt 5326687 5 23 [2, 3, 3, 541, 547] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime541 | exact ecPrime547

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime263 : Nat.Prime 263 := by norm_num

private theorem ecPrime2059817 : Nat.Prime 2059817 := by
  refine fastPratt 2059817 3 21 [2, 2, 2, 11, 89, 263] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime89 | exact ecPrime263

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime36973 : Nat.Prime 36973 := by norm_num

private theorem ecPrime6433303 : Nat.Prime 6433303 := by
  refine fastPratt 6433303 3 23 [2, 3, 29, 36973] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime29 | exact ecPrime36973

private theorem ecPrime1646925569 : Nat.Prime 1646925569 := by
  refine fastPratt 1646925569 3 31 [2, 2, 2, 2, 2, 2, 2, 2, 6433303] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime6433303

private theorem ecPrime389 : Nat.Prime 389 := by norm_num

private theorem ecPrime1471 : Nat.Prime 1471 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime739 : Nat.Prime 739 := by norm_num

private theorem ecPrime2503 : Nat.Prime 2503 := by norm_num

private theorem ecPrime7321 : Nat.Prime 7321 := by norm_num

private theorem ecPrime149 : Nat.Prime 149 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime9871 : Nat.Prime 9871 := by norm_num

private theorem ecPrime3115109923 : Nat.Prime 3115109923 := by
  refine fastPratt 3115109923 2 32 [2, 3, 149, 353, 9871] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime149 | exact ecPrime353 | exact ecPrime9871

private theorem ecPrime136834318477699 : Nat.Prime 136834318477699 := by
  refine fastPratt 136834318477699 10 47 [2, 3, 7321, 3115109923] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7321 | exact ecPrime3115109923

private theorem ecPrime5278403227437782429487495421540000974985551880091 : Nat.Prime 5278403227437782429487495421540000974985551880091 := by
  refine partialOrder 5278403227437782429487495421540000974985551880091 4076456832013831899179589835180391252998640985458 2933484227180005810110970 82 [2, 5, 19, 61, 739, 2503, 136834318477699] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime19 | exact ecPrime61 | exact ecPrime739 | exact ecPrime2503 | exact ecPrime136834318477699

private theorem ecPrime1211266859019512560789072499353313263735784503235762317 : Nat.Prime 1211266859019512560789072499353313263735784503235762317 := by
  refine fastPratt 1211266859019512560789072499353313263735784503235762317 2 180 [2, 2, 3, 13, 1471, 5278403227437782429487495421540000974985551880091] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime1471 | exact ecPrime5278403227437782429487495421540000974985551880091

private theorem ecPrime942365616317180772293898404496877719186440343517423082627 : Nat.Prime 942365616317180772293898404496877719186440343517423082627 := by
  refine fastPratt 942365616317180772293898404496877719186440343517423082627 2 190 [2, 389, 1211266859019512560789072499353313263735784503235762317] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime389 | exact ecPrime1211266859019512560789072499353313263735784503235762317

private theorem ecPrime38362180828160262459194787338349273860231205428593019257646766890587840453 : Nat.Prime 38362180828160262459194787338349273860231205428593019257646766890587840453 := by
  refine fastPratt 38362180828160262459194787338349273860231205428593019257646766890587840453 5 245 [2, 2, 3, 2059817, 1646925569, 942365616317180772293898404496877719186440343517423082627] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2059817 | exact ecPrime1646925569 | exact ecPrime942365616317180772293898404496877719186440343517423082627

private theorem ecPrime7422158428955079524761782401733098223593297790251533811134927668552264339982391881943 : Nat.Prime 7422158428955079524761782401733098223593297790251533811134927668552264339982391881943 := by
  refine fastPratt 7422158428955079524761782401733098223593297790251533811134927668552264339982391881943 5 282 [2, 11, 13, 127, 5326687, 38362180828160262459194787338349273860231205428593019257646766890587840453] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime127 | exact ecPrime5326687 | exact ecPrime38362180828160262459194787338349273860231205428593019257646766890587840453

public theorem primeLeaf : Nat.Prime 7422158428955079524761782401733098223593297790251533811134927668552264339982391881943 := ecPrime7422158428955079524761782401733098223593297790251533811134927668552264339982391881943

end TailCertificate.DNew.P2306F2

public theorem TailCertificate.DNew.prime_7422158428955079524761782401733098223593297790251533811134927668552264339982391881943 : Nat.Prime 7422158428955079524761782401733098223593297790251533811134927668552264339982391881943 := TailCertificate.DNew.P2306F2.primeLeaf

#print axioms TailCertificate.DNew.prime_7422158428955079524761782401733098223593297790251533811134927668552264339982391881943

