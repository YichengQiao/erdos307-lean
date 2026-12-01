import Erdos307.PairAudit.TreeCheck
import Erdos307.PairAudit.Filter.All

namespace PairBits.CoreSearch.Numerical
open Erdos307 Finset
set_option maxRecDepth 8192

def filteredTest : Leaf := fun cur sig rev rest => Filter.inspect sig (rejectPair cur rev rest)
def fastState (offset n cur sig : Nat) (picked : List Nat) :=
  walk tag filteredTest (choices.drop offset) n cur sig picked

theorem walk_mono (tag : Nat → Nat) {old new : Leaf}
    (h : ∀ a b c d,old a b c d=true → new a b c d=true)
    (xs : List Nat) (n cur sig : Nat) (picked : List Nat)
    (hold : walk tag old xs n cur sig picked=true) :
    walk tag new xs n cur sig picked=true := by
  induction xs generalizing n cur sig picked with
  | nil =>
    cases n with
    | zero => exact h _ _ _ _ hold
    | succ n => rfl
  | cons x xs ih =>
    cases n with
    | zero => exact h _ _ _ _ hold
    | succ n =>
      rw [walk] at hold ⊢
      split at hold <;> rename_i hc
      · simp only [hc,if_true]
      · rw [if_neg hc,Bool.and_eq_true]
        obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hold
        exact ⟨ih _ _ _ _ hl,ih _ _ _ _ hr⟩

theorem reuse {offset n cur sig : Nat} {picked : List Nat} (h : state offset n cur sig picked=true) :
    fastState offset n cur sig picked=true := by
  apply walk_mono tag (old:=smallTest) (new:=filteredTest) _ _ _ _ _ _ h
  intro a b c d hh
  unfold filteredTest Filter.inspect
  split
  · exact hh
  · rfl

theorem fastBranch {offset n x cur sig : Nat} {picked : List Nat}
    (hx : choices.drop offset = x::choices.drop (offset+1))
    (yes : fastState (offset+1) n (cur+atom x) (sig ^^^ tag x) (x::picked)=true)
    (no : fastState (offset+1) (n+1) cur sig picked=true) :
    fastState offset (n+1) cur sig picked=true := by
  unfold fastState
  rw [hx,walk]
  split
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨yes,no⟩

theorem small_filtered_of_check (checked : execute filteredTest=true)
    {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    {m r : Nat} (hm : m ∈ U) (hr : r ∈ U.erase m) (hrm : r < m)
    (hmax : ∀ p ∈ U.erase m,p ≤ r) (hs : mass (U.erase m) < 2)
    (bound : m ≤ 2000) : ¬IsCycle U := by
  intro cy
  rw [execute_eq] at checked
  obtain ⟨core,rest,hd,he,hr',ht⟩ := run_complete hp hc cy hm hr hrm hmax hs heads
    (head_mem hp hc cy hm hrm hmax) filteredTest checked
  have ha := Filter.inspect_sound (hp r (mem_of_mem_erase hr)) (hp m hm)
    (PairBits.Global.runner_up_ge hp hc hm hmax)
    (PairBits.Global.runner_up_le hp hc (mass_of_cycle hp cy) hm hr hrm) hrm bound
    (tag:=tagOf heads r ^^^ tagOf heads m) rfl (accept:=rejectPair _ core.reverse rest) ht
  exact Bool.noConfusion ((genuine_pair_survives hp hc cy hm hr hrm hs hd.nodup he hr').symm.trans ha)

#print axioms reuse
#print axioms small_filtered_of_check
end PairBits.CoreSearch.Numerical
