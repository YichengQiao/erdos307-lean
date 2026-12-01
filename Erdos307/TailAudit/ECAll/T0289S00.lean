module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0289
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime89 : Nat.Prime 89 := by norm_num

private theorem ecPrime191 : Nat.Prime 191 := by norm_num

private theorem ecPrime229 : Nat.Prime 229 := by norm_num

private theorem ecPrime601 : Nat.Prime 601 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime59 : Nat.Prime 59 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime10853 : Nat.Prime 10853 := by norm_num

private theorem ecPrime55817 : Nat.Prime 55817 := by norm_num

private theorem ecPrime29 : Nat.Prime 29 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime101 : Nat.Prime 101 := by norm_num

private theorem ecPrime277 : Nat.Prime 277 := by norm_num

private theorem ecPrime17837 : Nat.Prime 17837 := by norm_num

private theorem ecPrime53 : Nat.Prime 53 := by norm_num

private theorem ecPrime241 : Nat.Prime 241 := by norm_num

private theorem ecPrime37 : Nat.Prime 37 := by norm_num

private theorem ecPrime42437 : Nat.Prime 42437 := by norm_num

private theorem ecPrime31403381 : Nat.Prime 31403381 := by
  refine fastPratt 31403381 2 25 [2, 2, 5, 37, 42437] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime37 | exact ecPrime42437

private theorem ecPrime4011153855131 : Nat.Prime 4011153855131 := by
  refine fastPratt 4011153855131 2 42 [2, 5, 53, 241, 31403381] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime53 | exact ecPrime241 | exact ecPrime31403381

private theorem ecPrime72200769392359 : Nat.Prime 72200769392359 := by
  refine fastPratt 72200769392359 3 47 [2, 3, 3, 4011153855131] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime4011153855131

private theorem ecPrime806219677114322591300426802903858301073675547642057421 : Nat.Prime 806219677114322591300426802903858301073675547642057421 := by
  refine blsCheck 806219677114322591300426802903858301073675547642057421 579131226988426772256633931597376485368497770982220322 2161802581463893491113460 1735689654567426965367407 172512 1735689654567426965367406 81 [2, 2, 3, 5, 101, 277, 17837, 72200769392359] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime101 | exact ecPrime277 | exact ecPrime17837 | exact ecPrime72200769392359

private theorem ecPrime17736832896515097008609389663884882623620862048125263263 : Nat.Prime 17736832896515097008609389663884882623620862048125263263 := by
  refine fastPratt 17736832896515097008609389663884882623620862048125263263 5 184 [2, 11, 806219677114322591300426802903858301073675547642057421] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime806219677114322591300426802903858301073675547642057421

private theorem ecPrime8229890463983005011994756804042585537360079990330122154033 : Nat.Prime 8229890463983005011994756804042585537360079990330122154033 := by
  refine fastPratt 8229890463983005011994756804042585537360079990330122154033 3 193 [2, 2, 2, 2, 29, 17736832896515097008609389663884882623620862048125263263] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime29 | exact ecPrime17736832896515097008609389663884882623620862048125263263

private theorem ecPrime777740915685769902025959006290553904477226941376461910501042786850349 : Nat.Prime 777740915685769902025959006290553904477226941376461910501042786850349 := by
  refine fastPratt 777740915685769902025959006290553904477226941376461910501042786850349 2 229 [2, 2, 3, 13, 10853, 55817, 8229890463983005011994756804042585537360079990330122154033] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime10853 | exact ecPrime55817 | exact ecPrime8229890463983005011994756804042585537360079990330122154033

private theorem ecPrime806137791999288732688730821528234608637499451459999287777256861083828942689 : Nat.Prime 806137791999288732688730821528234608637499451459999287777256861083828942689 := by
  refine fastPratt 806137791999288732688730821528234608637499451459999287777256861083828942689 7 249 [2, 2, 2, 2, 2, 3, 3, 59, 61, 777740915685769902025959006290553904477226941376461910501042786850349] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime59 | exact ecPrime61 | exact ecPrime777740915685769902025959006290553904477226941376461910501042786850349

private theorem ecPrime663873408365381907525079619567227544788652581452823884132160491230336055207881998681889 : Nat.Prime 663873408365381907525079619567227544788652581452823884132160491230336055207881998681889 := by
  refine fastPratt 663873408365381907525079619567227544788652581452823884132160491230336055207881998681889 3 289 [2, 2, 2, 2, 2, 11, 89, 191, 229, 601, 806137791999288732688730821528234608637499451459999287777256861083828942689] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime89 | exact ecPrime191 | exact ecPrime229 | exact ecPrime601 | exact ecPrime806137791999288732688730821528234608637499451459999287777256861083828942689

public theorem hybridPrime663873408365381907525079619567227544788652581452823884132160491230336055207881998681889 : Nat.Prime 663873408365381907525079619567227544788652581452823884132160491230336055207881998681889 := ecPrime663873408365381907525079619567227544788652581452823884132160491230336055207881998681889

end TailCertificate.ECAll.T0289
