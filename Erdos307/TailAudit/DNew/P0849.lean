module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0849F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime14887 : Nat.Prime 14887 := by norm_num

private theorem ecPrime4614971 : Nat.Prime 4614971 := by
  refine fastPratt 4614971 2 23 [2, 5, 31, 14887] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime31 | exact ecPrime14887

private theorem ecPrime468511855921 : Nat.Prime 468511855921 := by
  refine fastPratt 468511855921 11 39 [2, 2, 2, 2, 3, 3, 3, 5, 47, 4614971] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime47 | exact ecPrime4614971

public theorem primeLeaf : Nat.Prime 468511855921 := ecPrime468511855921

end TailCertificate.DNew.P0849F0

public theorem TailCertificate.DNew.prime_468511855921 : Nat.Prime 468511855921 := TailCertificate.DNew.P0849F0.primeLeaf

#print axioms TailCertificate.DNew.prime_468511855921


namespace TailCertificate.DNew.P0849F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime137 : Nat.Prime 137 := by norm_num

private theorem ecPrime439 : Nat.Prime 439 := by norm_num

private theorem ecPrime1889 : Nat.Prime 1889 := by norm_num

private theorem ecPrime7159 : Nat.Prime 7159 := by norm_num

private theorem ecPrime97 : Nat.Prime 97 := by norm_num

private theorem ecPrime11003 : Nat.Prime 11003 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime36017 : Nat.Prime 36017 := by norm_num

private theorem ecPrime4826279 : Nat.Prime 4826279 := by
  refine fastPratt 4826279 29 23 [2, 67, 36017] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime67 | exact ecPrime36017

private theorem ecPrime8019698888771431886753819 : Nat.Prime 8019698888771431886753819 := by
  refine partialOrder 8019698888771431886753819 2172070021772502482604596 10302088280378 44 [2, 97, 11003, 4826279] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime97 | exact ecPrime11003 | exact ecPrime4826279

private theorem ecPrime2113355119871309042126903346552776853709 : Nat.Prime 2113355119871309042126903346552776853709 := by
  refine fastPratt 2113355119871309042126903346552776853709 2 131 [2, 2, 3, 3, 3, 3, 137, 439, 1889, 7159, 8019698888771431886753819] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime137 | exact ecPrime439 | exact ecPrime1889 | exact ecPrime7159 | exact ecPrime8019698888771431886753819

public theorem primeLeaf : Nat.Prime 2113355119871309042126903346552776853709 := ecPrime2113355119871309042126903346552776853709

end TailCertificate.DNew.P0849F1

public theorem TailCertificate.DNew.prime_2113355119871309042126903346552776853709 : Nat.Prime 2113355119871309042126903346552776853709 := TailCertificate.DNew.P0849F1.primeLeaf

#print axioms TailCertificate.DNew.prime_2113355119871309042126903346552776853709


namespace TailCertificate.DNew.P0849F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime31 : Nat.Prime 31 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime311 : Nat.Prime 311 := by norm_num

private theorem ecPrime26713 : Nat.Prime 26713 := by norm_num

private theorem ecPrime352007 : Nat.Prime 352007 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime15527 : Nat.Prime 15527 := by norm_num

private theorem ecPrime1024783 : Nat.Prime 1024783 := by
  refine fastPratt 1024783 5 20 [2, 3, 11, 15527] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime15527

private theorem ecPrime721461578963 : Nat.Prime 721461578963 := by
  refine fastPratt 721461578963 2 40 [2, 352007, 1024783] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime352007 | exact ecPrime1024783

private theorem ecPrime73205448218982580694404977062894698287254020872485324691073 : Nat.Prime 73205448218982580694404977062894698287254020872485324691073 := by
  refine blsCheck 73205448218982580694404977062894698287254020872485324691073 64031162651422732254032908622343577438196019723549503027469 276192798568412029397955456 246890299690805784065511115 959662 246890299690805784065511114 88 [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 31, 79, 311, 26713, 721461578963] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime31 | exact ecPrime79 | exact ecPrime311 | exact ecPrime26713 | exact ecPrime721461578963

public theorem primeLeaf : Nat.Prime 73205448218982580694404977062894698287254020872485324691073 := ecPrime73205448218982580694404977062894698287254020872485324691073

end TailCertificate.DNew.P0849F2

public theorem TailCertificate.DNew.prime_73205448218982580694404977062894698287254020872485324691073 : Nat.Prime 73205448218982580694404977062894698287254020872485324691073 := TailCertificate.DNew.P0849F2.primeLeaf

#print axioms TailCertificate.DNew.prime_73205448218982580694404977062894698287254020872485324691073

