import Erdos307.KillData
import Erdos307.FactorAudit.Core

set_option exponentiation.threshold 512
namespace NewFactor
open Erdos307

theorem pool_at {j k n : Nat} (h : j < k) :
    unpackPool (n / (2^320)^j) 20 ∈ unpackPools n k := by
  induction k generalizing n j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [unpackPools]
    | succ j =>
      rw [unpackPools]
      apply List.mem_cons_of_mem
      rw [pow_succ (2^320 : Nat) j,Nat.mul_comm ((2^320)^j) (2^320),← Nat.div_div_eq_div_mul]
      exact ih (by omega)

def pinnedAt (r : Row) : Bool :=
  match Erdos307.survivorChunks[(r.id-1)/500]? with
  | none => false
  | some c => decide ((r.id-1)%500 < c.1) &&
    (unpackPool (c.2 / (2^320)^((r.id-1)%500)) 20 == r.pool)

theorem pinned_of_check {r : Row} (h : pinnedAt r = true) :
    r.pool ∈ Erdos307.survivorPools := by
  cases hc : Erdos307.survivorChunks[(r.id-1)/500]? with
  | none => simp [pinnedAt,hc] at h
  | some c =>
    have hx : (r.id-1)%500<c.1 ∧ unpackPool (c.2 / (2^320)^((r.id-1)%500)) 20 = r.pool := by
      simpa only [pinnedAt,hc,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h
    unfold Erdos307.survivorPools
    exact List.mem_flatMap.mpr ⟨c,List.mem_of_getElem? hc, hx.2 ▸ pool_at hx.1⟩

end NewFactor
