import Erdos307.PairAudit.FastTags
import Erdos307.PairAudit.Projection.All

namespace PairBits.CoreSearch.Numerical
open Erdos307 Finset PairBits.Low
set_option maxRecDepth 8192

def smallTest : Leaf := fun cur sig revCore rest =>
  Projection.inspect sig (rejectPair cur revCore rest)

theorem head_mem {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    (cy : IsCycle U) {m r : Nat} (hm : m ∈ U) (hrm : r < m)
    (hmax : ∀ p ∈ U.erase m,p ≤ r) : ∀ p ∈ heads,p ∈ U.erase m ∧ p≠2 := by
  have facts : heads.all (fun p => decide (p.Prime ∧ p ≤ 103 ∧ p ≠ 2)) = true := by decide +kernel
  intro p h
  obtain ⟨hpr,hle,hodd⟩ := of_decide_eq_true (List.all_eq_true.mp facts p h)
  exact ⟨mem_of_mem_erase (PairBits.Global.cycle_forced_core hp hc cy hm hrm hmax hpr hle),hodd⟩

/-- One finite Boolean calculation eliminates the entire part of the pair
sector whose greatest prime is at most 2000. -/
theorem small_sector_of_check (checked : execute smallTest = true)
    {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (hc : U.card=60)
    {m r : Nat} (hm : m ∈ U) (hr : r ∈ U.erase m) (hrm : r < m)
    (hmax : ∀ p ∈ U.erase m,p ≤ r) (hs : mass (U.erase m) < 2)
    (bound : m ≤ 2000) : ¬IsCycle U := by
  intro cy
  rw [execute_eq] at checked
  obtain ⟨core,rest,hd,he,hr',ht⟩ := run_complete hp hc cy hm hr hrm hmax hs heads
    (head_mem hp hc cy hm hrm hmax) smallTest checked
  have ha := Projection.inspect_sound (hp r (mem_of_mem_erase hr)) (hp m hm)
    (PairBits.Global.runner_up_ge hp hc hm hmax)
    (PairBits.Global.runner_up_le hp hc (mass_of_cycle hp cy) hm hr hrm) hrm bound
    (tag:=tagOf heads r ^^^ tagOf heads m) rfl (accept:=rejectPair _ core.reverse rest) ht
  have hh := genuine_pair_survives hp hc cy hm hr hrm hs hd.nodup he hr'
  exact Bool.noConfusion (hh.symm.trans ha)

#print axioms small_sector_of_check
end PairBits.CoreSearch.Numerical
