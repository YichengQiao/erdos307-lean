module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECFastData

open TailCertificate.ModuleChecks


namespace TailCertificate.DNew.P0793F0
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime47 : Nat.Prime 47 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime3557243 : Nat.Prime 3557243 := by
  refine fastPratt 3557243 2 22 [2, 13, 41, 47, 71] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime41 | exact ecPrime47 | exact ecPrime71

private theorem ecPrime7114487 : Nat.Prime 7114487 := by
  refine fastPratt 7114487 5 23 [2, 3557243] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3557243

private theorem ecPrime14342805793 : Nat.Prime 14342805793 := by
  refine fastPratt 14342805793 5 34 [2, 2, 2, 2, 2, 3, 3, 7, 7114487] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime7114487

public theorem primeLeaf : Nat.Prime 14342805793 := ecPrime14342805793

end TailCertificate.DNew.P0793F0

public theorem TailCertificate.DNew.prime_14342805793 : Nat.Prime 14342805793 := TailCertificate.DNew.P0793F0.primeLeaf

#print axioms TailCertificate.DNew.prime_14342805793


namespace TailCertificate.DNew.P0793F1
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime43 : Nat.Prime 43 := by norm_num

private theorem ecPrime650329 : Nat.Prime 650329 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime45293 : Nat.Prime 45293 := by norm_num

private theorem ecPrime2717581 : Nat.Prime 2717581 := by
  refine fastPratt 2717581 6 22 [2, 2, 3, 5, 45293] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime45293

private theorem ecPrime303979338273629 : Nat.Prime 303979338273629 := by
  refine fastPratt 303979338273629 2 49 [2, 2, 43, 650329, 2717581] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime43 | exact ecPrime650329 | exact ecPrime2717581

private theorem ecPrime5961034823545864691 : Nat.Prime 5961034823545864691 := by
  refine fastPratt 5961034823545864691 2 63 [2, 5, 37, 53, 303979338273629] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime53 | exact ecPrime303979338273629

public theorem primeLeaf : Nat.Prime 5961034823545864691 := ecPrime5961034823545864691

end TailCertificate.DNew.P0793F1

public theorem TailCertificate.DNew.prime_5961034823545864691 : Nat.Prime 5961034823545864691 := TailCertificate.DNew.P0793F1.primeLeaf

#print axioms TailCertificate.DNew.prime_5961034823545864691


namespace TailCertificate.DNew.P0793F2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime239 : Nat.Prime 239 := by norm_num

private theorem ecPrime251 : Nat.Prime 251 := by norm_num

private theorem ecPrime541 : Nat.Prime 541 := by norm_num

private theorem ecPrime3359 : Nat.Prime 3359 := by norm_num

private theorem ecPrime347 : Nat.Prime 347 := by norm_num

private theorem ecPrime5051 : Nat.Prime 5051 := by norm_num

private theorem ecPrime7010789 : Nat.Prime 7010789 := by
  refine fastPratt 7010789 2 23 [2, 2, 347, 5051] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime347 | exact ecPrime5051

private theorem ecPrime224345249 : Nat.Prime 224345249 := by
  refine fastPratt 224345249 3 28 [2, 2, 2, 2, 2, 7010789] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7010789

private theorem ecPrime21221 : Nat.Prime 21221 := by norm_num

private theorem ecPrime402823 : Nat.Prime 402823 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime41 : Nat.Prime 41 := by norm_num

private theorem ecPrime113 : Nat.Prime 113 := by norm_num

private theorem ecPrime839 : Nat.Prime 839 := by norm_num

private theorem ecPrime1313835407 : Nat.Prime 1313835407 := by
  refine fastPratt 1313835407 5 31 [2, 13, 13, 41, 113, 839] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime13 | exact ecPrime41 | exact ecPrime113 | exact ecPrime839

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime647 : Nat.Prime 647 := by norm_num

private theorem ecPrime947 : Nat.Prime 947 := by norm_num

private theorem ecPrime11028763 : Nat.Prime 11028763 := by
  refine fastPratt 11028763 5 24 [2, 3, 3, 647, 947] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime647 | exact ecPrime947

private theorem ecPrime44115053 : Nat.Prime 44115053 := by
  refine fastPratt 44115053 2 26 [2, 2, 11028763] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11028763

private theorem ecPrime461 : Nat.Prime 461 := by norm_num

private theorem ecPrime71 : Nat.Prime 71 := by norm_num

private theorem ecPrime2591 : Nat.Prime 2591 := by norm_num

private theorem ecPrime73897 : Nat.Prime 73897 := by norm_num

private theorem ecPrime11823521 : Nat.Prime 11823521 := by
  refine fastPratt 11823521 3 24 [2, 2, 2, 2, 2, 5, 73897] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime73897

private theorem ecPrime378352673 : Nat.Prime 378352673 := by
  refine fastPratt 378352673 3 29 [2, 2, 2, 2, 2, 11823521] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11823521

private theorem ecPrime1765091956327315356730557833 : Nat.Prime 1765091956327315356730557833 := by
  refine partialOrder 1765091956327315356730557833 1541557495469570088990957519 6124987974842264 53 [2, 2, 2, 11, 71, 2591, 378352673] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime71 | exact ecPrime2591 | exact ecPrime378352673

private theorem ecPrime8137073918668923794527871610131 : Nat.Prime 8137073918668923794527871610131 := by
  refine fastPratt 8137073918668923794527871610131 6 103 [2, 5, 461, 1765091956327315356730557833] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime461 | exact ecPrime1765091956327315356730557833

private theorem ecPrime4762062154382705686295772630927078316175839 : Nat.Prime 4762062154382705686295772630927078316175839 := by
  refine fastPratt 4762062154382705686295772630927078316175839 6 142 [2, 3, 3, 11, 67, 44115053, 8137073918668923794527871610131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime11 | exact ecPrime67 | exact ecPrime44115053 | exact ecPrime8137073918668923794527871610131

private theorem ecPrime1604491352396611626175949895279379172169331123156313519364859771 : Nat.Prime 1604491352396611626175949895279379172169331123156313519364859771 := by
  refine fastPratt 1604491352396611626175949895279379172169331123156313519364859771 3 210 [2, 3, 5, 21221, 402823, 1313835407, 4762062154382705686295772630927078316175839] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime21221 | exact ecPrime402823 | exact ecPrime1313835407 | exact ecPrime4762062154382705686295772630927078316175839

private theorem ecPrime8240478748281388396392582068804421923314994360036355170218754368613453863447936473691 : Nat.Prime 8240478748281388396392582068804421923314994360036355170218754368613453863447936473691 := by
  refine fastPratt 8240478748281388396392582068804421923314994360036355170218754368613453863447936473691 13 283 [2, 3, 5, 7, 239, 251, 541, 3359, 224345249, 1604491352396611626175949895279379172169331123156313519364859771] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime7 | exact ecPrime239 | exact ecPrime251 | exact ecPrime541 | exact ecPrime3359 | exact ecPrime224345249 | exact ecPrime1604491352396611626175949895279379172169331123156313519364859771

public theorem primeLeaf : Nat.Prime 8240478748281388396392582068804421923314994360036355170218754368613453863447936473691 := ecPrime8240478748281388396392582068804421923314994360036355170218754368613453863447936473691

end TailCertificate.DNew.P0793F2

public theorem TailCertificate.DNew.prime_8240478748281388396392582068804421923314994360036355170218754368613453863447936473691 : Nat.Prime 8240478748281388396392582068804421923314994360036355170218754368613453863447936473691 := TailCertificate.DNew.P0793F2.primeLeaf

#print axioms TailCertificate.DNew.prime_8240478748281388396392582068804421923314994360036355170218754368613453863447936473691

