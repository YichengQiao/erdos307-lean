import Erdos307.FactorAudit.All
import Erdos307.FactorAudit.Pinned
import Mathlib.Data.List.Nodup

namespace NewFactor
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option exponentiation.threshold 512

theorem groups_pinned : groups.all (·.all pinnedAt) = true := by decide

theorem survivors {r : Row} (hr : r ∈ rows) : r.pool ∈ Erdos307.survivorPools := by
  obtain ⟨g,hg,h⟩ := List.mem_flatten.mp hr
  exact pinned_of_check (List.all_eq_true.mp (List.all_eq_true.mp groups_pinned g hg) r h)

def code (l : List Nat) := l.foldl (fun x y => 65536*x + y) 0

theorem distinct_pools : (rows.map Row.pool).Nodup := by
  apply List.Nodup.of_map code
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.isChain_iff_pairwise.mp
  decide

theorem distinct_ids : (rows.map Row.id).Nodup := by
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.isChain_iff_pairwise.mp
  decide

#print axioms NewFactor.survivors
#print axioms NewFactor.distinct_pools
end NewFactor
