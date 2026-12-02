import Erdos307.TailAudit.SieveGrid
import Erdos307.TailAudit.Family
import Next61Opp.TailResidues

namespace Erdos307.Next61.FrameFive
open Finset Scenario283 Frame283 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def big (u : ℕ) := k*u+d
def little (u : ℕ) := km*u+d
def product (u : ℕ) := d*u
def excluded (u : ℕ) := ∀ v, ¬ NatTail (big u) (little u) (product u) v

private theorem seed_arith : dprod seed = d ∧ csum seed + 2*dprod seed = k := by decide +kernel
private theorem signs : k=km+4*d := by decide +kernel

theorem original {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hur : u ∉ seed)
    (hvr : v ∉ seed) (hne : u ≠ v) (hc : excluded u) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 := by
  have hp {x : ℕ} (hx : x ∈ (seed ∪ {u}) ∪ {v}) : x.Prime := by
    rw [← hu] at hx
    exact (mem_union.mp hx).elim (hP _) (hQ _)
  have hpU : u.Prime := hp (by simp)
  have hpV : v.Prime := hp (by simp)
  have hprod : dprod (seed ∪ {u}) = product u := by
    rw [dprod_insert_prime hur,seed_arith.1]; rfl
  have hbig : csum (seed ∪ {u}) + 2 * dprod (seed ∪ {u}) = big u := by
    rw [csum_insert_prime hur hpU.pos, dprod_insert_prime hur]
    unfold big
    rw [← seed_arith.2, ← seed_arith.1]
    ring
  have hrel : big u = little u + 4*product u := by
    unfold big little product; rw [signs]; ring
  exact excludes_family (S:=seed ∪ {u}) (fun _ hx => hp (mem_union_left _ hx))
    hprod hbig hrel hc hpV (by simp [hvr,Ne.symm hne]) hP hQ hu

def conflict (r : ℕ × Bool × ℕ) : Bool :=
  killCheck (if r.2.1 then big r.1 else little r.1) (product r.1) r.2.2 1024

theorem conflict_sound {u l : ℕ} {side : Bool} (hc : conflict (u,side,l) = true) :
    excluded u := by
  intro v ht
  obtain ⟨x,y,_,hx,hy⟩ := ht
  cases side with
  | true =>
    have hneg := killCheck_sound (show killCheck (big u) (product u) l 1024 = true from hc) (x:ℤ) (v:ℤ)
    exact hneg (by exact_mod_cast (show x^2=big u*v+product u by simpa [pow_two] using hx))
  | false =>
    have hneg := killCheck_sound (show killCheck (little u) (product u) l 1024 = true from hc) (y:ℤ) (v:ℤ)
    exact hneg (by exact_mod_cast (show y^2=little u*v+product u by simpa [pow_two] using hy))

end Erdos307.Next61.FrameFive

