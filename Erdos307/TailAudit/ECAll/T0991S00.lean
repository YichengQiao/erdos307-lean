module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T0991
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime5 : Nat.Prime 5 := by norm_num

private theorem ecPrime61 : Nat.Prime 61 := by norm_num

private theorem ecPrime79 : Nat.Prime 79 := by norm_num

private theorem ecPrime22159 : Nat.Prime 22159 := by norm_num

private theorem ecPrime13 : Nat.Prime 13 := by norm_num

private theorem ecPrime23 : Nat.Prime 23 := by norm_num

private theorem ecPrime1223 : Nat.Prime 1223 := by norm_num

private theorem ecPrime39493117 : Nat.Prime 39493117 := by
  refine fastPratt 39493117 2 26 [2, 2, 3, 3, 3, 13, 23, 1223] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime13 | exact ecPrime23 | exact ecPrime1223

private theorem ecPrime17 : Nat.Prime 17 := by norm_num

private theorem ecPrime32917 : Nat.Prime 32917 := by norm_num

private theorem ecPrime4851636631 : Nat.Prime 4851636631 := by
  refine fastPratt 4851636631 15 33 [2, 3, 5, 17, 17, 17, 32917] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime17 | exact ecPrime32917

private theorem ecPrime562868466677619481407668362976743241468599409609612192205755249834929285338297341011 : Nat.Prime 562868466677619481407668362976743241468599409609612192205755249834929285338297341011 := by
  refine blsCheck 562868466677619481407668362976743241468599409609612192205755249834929285338297341011 142669945013997815632695846226090667276153031766041080277870943575823064138583234410 16573024826397649218033801270 4465486671018492659309786933 2049289699808516610302493809 4465486671018492659309786932 94 [2, 3, 3, 3, 3, 5, 61, 79, 22159, 39493117, 4851636631] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime5 | exact ecPrime61 | exact ecPrime79 | exact ecPrime22159 | exact ecPrime39493117 | exact ecPrime4851636631

public theorem hybridPrime562868466677619481407668362976743241468599409609612192205755249834929285338297341011 : Nat.Prime 562868466677619481407668362976743241468599409609612192205755249834929285338297341011 := ecPrime562868466677619481407668362976743241468599409609612192205755249834929285338297341011

end TailCertificate.ECAll.T0991
