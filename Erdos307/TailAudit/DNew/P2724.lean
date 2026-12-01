module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P2724F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime50647 : Nat.Prime 50647 := by norm_num

public theorem primeLeaf : Nat.Prime 50647 := ecPrime50647

end TailCertificate.DNew.P2724F0

public theorem TailCertificate.DNew.prime_50647 : Nat.Prime 50647 := TailCertificate.DNew.P2724F0.primeLeaf

#print axioms TailCertificate.DNew.prime_50647


namespace TailCertificate.DNew.P2724F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime200063 : Nat.Prime 200063 := by norm_num

public theorem primeLeaf : Nat.Prime 200063 := ecPrime200063

end TailCertificate.DNew.P2724F1

public theorem TailCertificate.DNew.prime_200063 : Nat.Prime 200063 := TailCertificate.DNew.P2724F1.primeLeaf

#print axioms TailCertificate.DNew.prime_200063


namespace TailCertificate.DNew.P2724F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime2393 : Nat.Prime 2393 := by norm_num

private theorem ecPrime58494493 : Nat.Prime 58494493 := by
  refine fastPratt 58494493 2 26 [2, 2, 3, 3, 7, 97, 2393] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime97 | exact ecPrime2393

private theorem ecPrime5966438287 : Nat.Prime 5966438287 := by
  refine fastPratt 5966438287 3 33 [2, 3, 17, 58494493] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime17 | exact ecPrime58494493

private theorem ecPrime3036976752465871 : Nat.Prime 3036976752465871 := by
  refine fastPratt 3036976752465871 3 52 [2, 3, 5, 19, 19, 47, 5966438287] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime19 | exact ecPrime47 | exact ecPrime5966438287

private theorem ecPrime85035349069044389 : Nat.Prime 85035349069044389 := by
  refine fastPratt 85035349069044389 2 57 [2, 2, 7, 3036976752465871] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime3036976752465871

public theorem primeLeaf : Nat.Prime 85035349069044389 := ecPrime85035349069044389

end TailCertificate.DNew.P2724F2

public theorem TailCertificate.DNew.prime_85035349069044389 : Nat.Prime 85035349069044389 := TailCertificate.DNew.P2724F2.primeLeaf

#print axioms TailCertificate.DNew.prime_85035349069044389


namespace TailCertificate.DNew.P2724F3
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime19 : Nat.Prime 19 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime197 : Nat.Prime 197 := by norm_num

private theorem ecPrime2459 : Nat.Prime 2459 := by norm_num

private theorem ecPrime15122851 : Nat.Prime 15122851 := by
  refine fastPratt 15122851 2 24 [2, 3, 5, 5, 41, 2459] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime41 | exact ecPrime2459

private theorem ecPrime566274732255173 : Nat.Prime 566274732255173 := by
  refine fastPratt 566274732255173 2 50 [2, 2, 19, 41, 61, 197, 15122851] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime19 | exact ecPrime41 | exact ecPrime61 | exact ecPrime197 | exact ecPrime15122851

private theorem ecPrime17039206693558155571 : Nat.Prime 17039206693558155571 := by
  refine fastPratt 17039206693558155571 2 64 [2, 3, 5, 17, 59, 566274732255173] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime59 | exact ecPrime566274732255173

public theorem primeLeaf : Nat.Prime 17039206693558155571 := ecPrime17039206693558155571

end TailCertificate.DNew.P2724F3

public theorem TailCertificate.DNew.prime_17039206693558155571 : Nat.Prime 17039206693558155571 := TailCertificate.DNew.P2724F3.primeLeaf

#print axioms TailCertificate.DNew.prime_17039206693558155571


namespace TailCertificate.DNew.P2724F4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime157 : Nat.Prime 157 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime107 : Nat.Prime 107 := by norm_num

private theorem ecPrime641 : Nat.Prime 641 := by norm_num

private theorem ecPrime1920437 : Nat.Prime 1920437 := by
  refine fastPratt 1920437 2 21 [2, 2, 7, 107, 641] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime107 | exact ecPrime641

private theorem ecPrime133821101112734209663 : Nat.Prime 133821101112734209663 := by
  refine partialOrder 133821101112734209663 57649126734269884025 526434031314 39 [2, 3, 3, 97, 157, 1920437] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime97 | exact ecPrime157 | exact ecPrime1920437

public theorem primeLeaf : Nat.Prime 133821101112734209663 := ecPrime133821101112734209663

end TailCertificate.DNew.P2724F4

public theorem TailCertificate.DNew.prime_133821101112734209663 : Nat.Prime 133821101112734209663 := TailCertificate.DNew.P2724F4.primeLeaf

#print axioms TailCertificate.DNew.prime_133821101112734209663


namespace TailCertificate.DNew.P2724F5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime103 : Nat.Prime 103 := by norm_num

private theorem ecPrime227 : Nat.Prime 227 := by norm_num

private theorem ecPrime18003371 : Nat.Prime 18003371 := by
  refine fastPratt 18003371 2 25 [2, 5, 7, 11, 103, 227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime7 | exact ecPrime11 | exact ecPrime103 | exact ecPrime227

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime20274091 : Nat.Prime 20274091 := by
  refine fastPratt 20274091 2 25 [2, 3, 5, 41, 53, 311] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime41 | exact ecPrime53 | exact ecPrime311

private theorem ecPrime269 : Nat.Prime 269 := by norm_num

private theorem ecPrime1201 : Nat.Prime 1201 := by norm_num

private theorem ecPrime12601 : Nat.Prime 12601 := by norm_num

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime207481 : Nat.Prime 207481 := by norm_num

private theorem ecPrime64319111 : Nat.Prime 64319111 := by
  refine fastPratt 64319111 29 26 [2, 5, 31, 207481] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime207481

private theorem ecPrime3859146661 : Nat.Prime 3859146661 := by
  refine fastPratt 3859146661 6 32 [2, 2, 3, 5, 64319111] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime64319111

private theorem ecPrime524843945897 : Nat.Prime 524843945897 := by
  refine fastPratt 524843945897 3 39 [2, 2, 2, 17, 3859146661] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime17 | exact ecPrime3859146661

private theorem ecPrime346134991685802732850267 : Nat.Prime 346134991685802732850267 := by
  refine fastPratt 346134991685802732850267 3 79 [2, 3, 3, 3, 3, 269, 1201, 12601, 524843945897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime269 | exact ecPrime1201 | exact ecPrime12601 | exact ecPrime524843945897

private theorem ecPrime407019194543888064803590146873227 : Nat.Prime 407019194543888064803590146873227 := by
  refine fastPratt 407019194543888064803590146873227 2 109 [2, 29, 20274091, 346134991685802732850267] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime20274091 | exact ecPrime346134991685802732850267

private theorem ecPrime16780473220403075084070163000576318034416931 : Nat.Prime 16780473220403075084070163000576318034416931 := by
  refine fastPratt 16780473220403075084070163000576318034416931 2 144 [2, 5, 229, 18003371, 407019194543888064803590146873227] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime229 | exact ecPrime18003371 | exact ecPrime407019194543888064803590146873227

public theorem primeLeaf : Nat.Prime 16780473220403075084070163000576318034416931 := ecPrime16780473220403075084070163000576318034416931

end TailCertificate.DNew.P2724F5

public theorem TailCertificate.DNew.prime_16780473220403075084070163000576318034416931 : Nat.Prime 16780473220403075084070163000576318034416931 := TailCertificate.DNew.P2724F5.primeLeaf

#print axioms TailCertificate.DNew.prime_16780473220403075084070163000576318034416931

