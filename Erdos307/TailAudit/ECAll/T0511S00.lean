module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0511
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime109 : Nat.Prime 109 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime4111 : Nat.Prime 4111 := by norm_num

private theorem ecPrime12037009 : Nat.Prime 12037009 := by
  refine fastPratt 12037009 11 24 [2, 2, 2, 2, 3, 61, 4111] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime61 | exact ecPrime4111

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime1823 : Nat.Prime 1823 := by norm_num

private theorem ecPrime3457 : Nat.Prime 3457 := by norm_num

private theorem ecPrime977 : Nat.Prime 977 := by norm_num

private theorem ecPrime15107 : Nat.Prime 15107 := by norm_num

private theorem ecPrime147595391 : Nat.Prime 147595391 := by
  refine fastPratt 147595391 11 28 [2, 5, 977, 15107] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime977 | exact ecPrime15107

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime107377 : Nat.Prime 107377 := by norm_num

private theorem ecPrime2731456127 : Nat.Prime 2731456127 := by
  refine fastPratt 2731456127 7 32 [2, 7, 23, 79, 107377] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime7 | exact ecPrime23 | exact ecPrime79 | exact ecPrime107377

private theorem ecPrime84046898983953461721182947346781299097052584393917679016750465705543001 : Nat.Prime 84046898983953461721182947346781299097052584393917679016750465705543001 := by
  refine blsCheck 84046898983953461721182947346781299097052584393917679016750465705543001 61009453773922698278322745012830344392322256234655301667039787266734507 2540698161259957054496927000 1586635306451808809466752609 13020136810953237 1586635306451808809466752608 92 [2, 2, 2, 5, 5, 5, 1823, 3457, 147595391, 2731456127] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime5 | exact ecPrime1823 | exact ecPrime3457 | exact ecPrime147595391 | exact ecPrime2731456127

private theorem ecPrime4631440273514095251032540526341855926407619522084991952638345726536397409486113203 : Nat.Prime 4631440273514095251032540526341855926407619522084991952638345726536397409486113203 := by
  refine fastPratt 4631440273514095251032540526341855926407619522084991952638345726536397409486113203 3 272 [2, 3, 7, 109, 12037009, 84046898983953461721182947346781299097052584393917679016750465705543001] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime109 | exact ecPrime12037009 | exact ecPrime84046898983953461721182947346781299097052584393917679016750465705543001

public theorem hybridPrime4631440273514095251032540526341855926407619522084991952638345726536397409486113203 : Nat.Prime 4631440273514095251032540526341855926407619522084991952638345726536397409486113203 := ecPrime4631440273514095251032540526341855926407619522084991952638345726536397409486113203

end TailCertificate.ECAll.T0511
