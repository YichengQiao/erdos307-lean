module

public import Mathlib.Data.Nat.Prime.Basic
import Erdos307.TailAudit.ECModuleChecks


open TailCertificate.ModuleChecks

namespace TailCertificate.ECAll.T1031
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem ecPrime2 : Nat.Prime 2 := by norm_num

private theorem ecPrime3 : Nat.Prime 3 := by norm_num

private theorem ecPrime2293 : Nat.Prime 2293 := by norm_num

private theorem ecPrime31607 : Nat.Prime 31607 := by norm_num

private theorem ecPrime85691 : Nat.Prime 85691 := by norm_num

private theorem ecPrime11 : Nat.Prime 11 := by norm_num

private theorem ecPrime895231 : Nat.Prime 895231 := by norm_num

private theorem ecPrime19695083 : Nat.Prime 19695083 := by
  refine fastPratt 19695083 2 25 [2, 11, 895231] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime11 | exact ecPrime895231

private theorem ecPrime7 : Nat.Prime 7 := by norm_num

private theorem ecPrime67 : Nat.Prime 67 := by norm_num

private theorem ecPrime46447 : Nat.Prime 46447 := by norm_num

private theorem ecPrime43915824289 : Nat.Prime 43915824289 := by
  refine fastPratt 43915824289 11 36 [2, 2, 2, 2, 2, 3, 3, 7, 7, 67, 46447] ?_ (by decide) (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime7 | exact ecPrime67 | exact ecPrime46447

private theorem ecPrime4084087556438479166767381946390872469474312837016784343174233753396602607890110773364587 : Nat.Prime 4084087556438479166767381946390872469474312837016784343174233753396602607890110773364587 := by
  refine blsCheck 4084087556438479166767381946390872469474312837016784343174233753396602607890110773364587 1657163795144967853500276949284478408039056570259148211202472337178421028236275609337612 32229431626467754086569347016802 739486289175948268258498073537 3931784902531570656908578 739486289175948268258498073536 105 [2, 3, 2293, 31607, 85691, 19695083, 43915824289] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
  intro u h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ecPrime2 | exact ecPrime3 | exact ecPrime2293 | exact ecPrime31607 | exact ecPrime85691 | exact ecPrime19695083 | exact ecPrime43915824289

public theorem hybridPrime4084087556438479166767381946390872469474312837016784343174233753396602607890110773364587 : Nat.Prime 4084087556438479166767381946390872469474312837016784343174233753396602607890110773364587 := ecPrime4084087556438479166767381946390872469474312837016784343174233753396602607890110773364587

end TailCertificate.ECAll.T1031
