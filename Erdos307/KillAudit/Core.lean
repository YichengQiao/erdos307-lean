import Erdos307.KillSearch
import Erdos307.FactorAudit.Pinned

namespace CertifiedKill
open Erdos307
set_option exponentiation.threshold 2048

def classified (V : List Nat) := (∃ c, leafKilled V c = true) ∨ V ∈ survivorPools
def covers (xs : List Nat) (n cur : Nat) (chosen : List Nat) :=
  ∀ V ∈ enumA xs n cur chosen, classified V

theorem branch {x n cur : Nat} {xs chosen : List Nat}
    (h₁ : covers xs n (cur + wt x) (x::chosen))
    (h₂ : covers xs (n+1) cur chosen) : covers (x::xs) (n+1) cur chosen := by
  intro V hV
  rw [enumA] at hV
  split at hV
  · contradiction
  · exact (List.mem_append.mp hV).elim (h₁ V) (h₂ V)

def survivorAt (i : Nat) : Option (List Nat) := do
  let c ← survivorChunks[i/500]?
  if i%500 < c.1 then some (unpackPool (c.2 / (2^320)^(i%500)) 20) else none

theorem survivorAt_mem {i : Nat} {v : List Nat} (h : survivorAt i = some v) :
    v ∈ survivorPools := by
  cases he : survivorChunks[i/500]? with
  | none => simp [survivorAt,he] at h
  | some c =>
    by_cases hj : i%500 < c.1
    · have hv : unpackPool (c.2 / (2^320)^(i%500)) 20 = v := by simpa [survivorAt,he,hj] using h
      unfold survivorPools
      exact List.mem_flatMap.mpr ⟨c,List.mem_of_getElem? he,hv ▸ NewFactor.pool_at hj⟩
    · simp [survivorAt,he,hj] at h

def slice (i n : Nat) := (List.range n).filterMap fun j => survivorAt (i+j)

theorem leaf {xs chosen cs : List Nat} {n cur i len : Nat}
    (h : checkAll (enumA xs n cur chosen) cs (slice i len) = true) :
    covers xs n cur chosen := by
  intro V hV
  rcases checkAll_sound _ _ _ h V hV with hk | hs
  · exact Or.inl hk
  · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hs
    exact Or.inr (survivorAt_mem hj)

end CertifiedKill
