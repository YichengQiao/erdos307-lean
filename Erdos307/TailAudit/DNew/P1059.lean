module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P1059F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime353 : Nat.Prime 353 := by norm_num

private theorem ecPrime3989 : Nat.Prime 3989 := by norm_num

private theorem ecPrime83059 : Nat.Prime 83059 := by norm_num

private theorem ecPrime441161011514117 : Nat.Prime 441161011514117 := by
  refine fastPratt 441161011514117 2 49 [2, 2, 23, 41, 353, 3989, 83059] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime23 | exact ecPrime41 | exact ecPrime353 | exact ecPrime3989 | exact ecPrime83059

private theorem ecPrime1597519273260155387868359701751641 : Nat.Prime 1597519273260155387868359701751641 := by
  refine partialOrder 1597519273260155387868359701751641 138053804385643866935512172372327 582332535198634440 60 [2, 2, 2, 3, 5, 11, 441161011514117] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime11 | exact ecPrime441161011514117

private theorem ecPrime172532081512096781889782847789177229 : Nat.Prime 172532081512096781889782847789177229 := by
  refine fastPratt 172532081512096781889782847789177229 7 118 [2, 2, 3, 3, 3, 1597519273260155387868359701751641] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime1597519273260155387868359701751641

public theorem primeLeaf : Nat.Prime 172532081512096781889782847789177229 := ecPrime172532081512096781889782847789177229

end TailCertificate.DNew.P1059F0

public theorem TailCertificate.DNew.prime_172532081512096781889782847789177229 : Nat.Prime 172532081512096781889782847789177229 := TailCertificate.DNew.P1059F0.primeLeaf

#print axioms TailCertificate.DNew.prime_172532081512096781889782847789177229


namespace TailCertificate.DNew.P1059F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime677 : Nat.Prime 677 := by norm_num

private theorem ecPrime853 : Nat.Prime 853 := by norm_num

private theorem ecPrime392687081 : Nat.Prime 392687081 := by
  refine fastPratt 392687081 3 29 [2, 2, 2, 5, 17, 677, 853] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime17 | exact ecPrime677 | exact ecPrime853

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime313 : Nat.Prime 313 := by norm_num

private theorem ecPrime367 : Nat.Prime 367 := by norm_num

private theorem ecPrime4889 : Nat.Prime 4889 := by norm_num

private theorem ecPrime3588527 : Nat.Prime 3588527 := by
  refine fastPratt 3588527 5 22 [2, 367, 4889] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime367 | exact ecPrime4889

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime10729 : Nat.Prime 10729 := by norm_num

private theorem ecPrime69859 : Nat.Prime 69859 := by norm_num

private theorem ecPrime87473 : Nat.Prime 87473 := by norm_num

private theorem ecPrime166532754733748963712077030475007002512469088163 : Nat.Prime 166532754733748963712077030475007002512469088163 := by
  refine blsCheck 166532754733748963712077030475007002512469088163 130767663284319311253555127060148332872824444560 102408654674568286 52744413790912869 15879116837443 52744413790912868 57 [2, 11, 71, 10729, 69859, 87473] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime71 | exact ecPrime10729 | exact ecPrime69859 | exact ecPrime87473

private theorem ecPrime122331406811568935419759936259892081144333838883810294546503 : Nat.Prime 122331406811568935419759936259892081144333838883810294546503 := by
  refine fastPratt 122331406811568935419759936259892081144333838883810294546503 3 197 [2, 3, 109, 313, 3588527, 166532754733748963712077030475007002512469088163] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime109 | exact ecPrime313 | exact ecPrime3588527 | exact ecPrime166532754733748963712077030475007002512469088163

private theorem ecPrime788378489417997531416141044974903412708113977405208016090983363102695841997 : Nat.Prime 788378489417997531416141044974903412708113977405208016090983363102695841997 := by
  refine fastPratt 788378489417997531416141044974903412708113977405208016090983363102695841997 7 249 [2, 2, 3, 3, 3, 3, 37, 37, 37, 392687081, 122331406811568935419759936259892081144333838883810294546503] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime37 | exact ecPrime392687081 | exact ecPrime122331406811568935419759936259892081144333838883810294546503

public theorem primeLeaf : Nat.Prime 788378489417997531416141044974903412708113977405208016090983363102695841997 := ecPrime788378489417997531416141044974903412708113977405208016090983363102695841997

end TailCertificate.DNew.P1059F1

public theorem TailCertificate.DNew.prime_788378489417997531416141044974903412708113977405208016090983363102695841997 : Nat.Prime 788378489417997531416141044974903412708113977405208016090983363102695841997 := TailCertificate.DNew.P1059F1.primeLeaf

#print axioms TailCertificate.DNew.prime_788378489417997531416141044974903412708113977405208016090983363102695841997

