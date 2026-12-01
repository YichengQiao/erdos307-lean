module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P3613F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime282389 : Nat.Prime 282389 := by norm_num

public theorem primeLeaf : Nat.Prime 282389 := ecPrime282389

end TailCertificate.DNew.P3613F0

public theorem TailCertificate.DNew.prime_282389 : Nat.Prime 282389 := TailCertificate.DNew.P3613F0.primeLeaf

#print axioms TailCertificate.DNew.prime_282389


namespace TailCertificate.DNew.P3613F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime26251 : Nat.Prime 26251 := by norm_num

private theorem ecPrime96393673 : Nat.Prime 96393673 := by
  refine fastPratt 96393673 5 27 [2, 2, 2, 3, 3, 3, 17, 26251] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime26251

public theorem primeLeaf : Nat.Prime 96393673 := ecPrime96393673

end TailCertificate.DNew.P3613F1

public theorem TailCertificate.DNew.prime_96393673 : Nat.Prime 96393673 := TailCertificate.DNew.P3613F1.primeLeaf

#print axioms TailCertificate.DNew.prime_96393673


namespace TailCertificate.DNew.P3613F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime211 : Nat.Prime 211 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime127 : Nat.Prime 127 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime2003 : Nat.Prime 2003 := by norm_num

private theorem ecPrime1333999 : Nat.Prime 1333999 := by
  refine fastPratt 1333999 31 21 [2, 3, 3, 37, 2003] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime2003

private theorem ecPrime316133751019 : Nat.Prime 316133751019 := by
  refine fastPratt 316133751019 7 39 [2, 3, 127, 311, 1333999] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime127 | exact ecPrime311 | exact ecPrime1333999

private theorem ecPrime159331410513577 : Nat.Prime 159331410513577 := by
  refine fastPratt 159331410513577 10 48 [2, 2, 2, 3, 3, 7, 316133751019] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime316133751019

private theorem ecPrime5735930778488773 : Nat.Prime 5735930778488773 := by
  refine fastPratt 5735930778488773 2 53 [2, 2, 3, 3, 159331410513577] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime159331410513577

private theorem ecPrime917748924558203681 : Nat.Prime 917748924558203681 := by
  refine fastPratt 917748924558203681 3 60 [2, 2, 2, 2, 2, 5, 5735930778488773] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime5735930778488773

private theorem ecPrime2887238116660108780427 : Nat.Prime 2887238116660108780427 := by
  refine fastPratt 2887238116660108780427 2 72 [2, 11, 11, 13, 917748924558203681] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime13 | exact ecPrime917748924558203681

private theorem ecPrime644541262686969363924962627 : Nat.Prime 644541262686969363924962627 := by
  refine fastPratt 644541262686969363924962627 2 90 [2, 23, 23, 211, 2887238116660108780427] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime211 | exact ecPrime2887238116660108780427

public theorem primeLeaf : Nat.Prime 644541262686969363924962627 := ecPrime644541262686969363924962627

end TailCertificate.DNew.P3613F2

public theorem TailCertificate.DNew.prime_644541262686969363924962627 : Nat.Prime 644541262686969363924962627 := TailCertificate.DNew.P3613F2.primeLeaf

#print axioms TailCertificate.DNew.prime_644541262686969363924962627


namespace TailCertificate.DNew.P3613F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5227 : Nat.Prime 5227 := by norm_num

private theorem ecPrime21493 : Nat.Prime 21493 := by norm_num

private theorem ecPrime4044380797 : Nat.Prime 4044380797 := by
  refine fastPratt 4044380797 2 32 [2, 2, 3, 3, 5227, 21493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5227 | exact ecPrime21493

private theorem ecPrime16177523189 : Nat.Prime 16177523189 := by
  refine fastPratt 16177523189 2 34 [2, 2, 4044380797] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime4044380797

private theorem ecPrime226485324647 : Nat.Prime 226485324647 := by
  refine fastPratt 226485324647 5 38 [2, 7, 16177523189] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime16177523189

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime139 : Nat.Prime 139 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime433 : Nat.Prime 433 := by norm_num

private theorem ecPrime1699 : Nat.Prime 1699 := by norm_num

private theorem ecPrime4801 : Nat.Prime 4801 := by norm_num

private theorem ecPrime105958118011 : Nat.Prime 105958118011 := by
  refine fastPratt 105958118011 3 37 [2, 3, 5, 433, 1699, 4801] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime433 | exact ecPrime1699 | exact ecPrime4801

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime8389 : Nat.Prime 8389 := by norm_num

private theorem ecPrime34543 : Nat.Prime 34543 := by norm_num

private theorem ecPrime251530105037 : Nat.Prime 251530105037 := by
  refine fastPratt 251530105037 5 38 [2, 2, 7, 31, 8389, 34543] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime31 | exact ecPrime8389 | exact ecPrime34543

private theorem ecPrime180443938541884728580424691264112527002121696249841 : Nat.Prime 180443938541884728580424691264112527002121696249841 := by
  refine blsCheck 180443938541884728580424691264112527002121696249841 165181678259337332140597387789596924672637978715671 6396397572679121165137680 2624654068172868404602543 4 2624654068172868404602542 83 [2, 2, 2, 2, 3, 5, 105958118011, 251530105037] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime105958118011 | exact ecPrime251530105037

private theorem ecPrime11587748845282753499977712823598778259022251089772289339 : Nat.Prime 11587748845282753499977712823598778259022251089772289339 := by
  refine fastPratt 11587748845282753499977712823598778259022251089772289339 2 183 [2, 3, 7, 11, 139, 180443938541884728580424691264112527002121696249841] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime11 | exact ecPrime139 | exact ecPrime180443938541884728580424691264112527002121696249841

private theorem ecPrime834317916860358251998395323299112034649602078463604832409 : Nat.Prime 834317916860358251998395323299112034649602078463604832409 := by
  refine fastPratt 834317916860358251998395323299112034649602078463604832409 11 190 [2, 2, 2, 3, 3, 11587748845282753499977712823598778259022251089772289339] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11587748845282753499977712823598778259022251089772289339

private theorem ecPrime4912979870732101835383132034331593718615435830385083193493830194200199 : Nat.Prime 4912979870732101835383132034331593718615435830385083193493830194200199 := by
  refine fastPratt 4912979870732101835383132034331593718615435830385083193493830194200199 7 232 [2, 13, 226485324647, 834317916860358251998395323299112034649602078463604832409] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime226485324647 | exact ecPrime834317916860358251998395323299112034649602078463604832409

public theorem primeLeaf : Nat.Prime 4912979870732101835383132034331593718615435830385083193493830194200199 := ecPrime4912979870732101835383132034331593718615435830385083193493830194200199

end TailCertificate.DNew.P3613F3

public theorem TailCertificate.DNew.prime_4912979870732101835383132034331593718615435830385083193493830194200199 : Nat.Prime 4912979870732101835383132034331593718615435830385083193493830194200199 := TailCertificate.DNew.P3613F3.primeLeaf

#print axioms TailCertificate.DNew.prime_4912979870732101835383132034331593718615435830385083193493830194200199

