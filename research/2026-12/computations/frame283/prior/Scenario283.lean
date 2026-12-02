import Next61Opp.TwoTail
import Erdos307.JacobiAlg

namespace Erdos307.Next61.Scenario283
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def seed : Finset ℕ := insert 283 ((Finset.range 272).filter Nat.Prime)
def d : ℕ := 89614932947746824312581281189337780664011714542197166155937813710522935610392801569980513532045520099271104292810
def k : ℕ := 358663481382544025493486265188272741230701620929267739933475067563391792102461282887460700582866708611116304520437

private theorem seed_data : dprod seed = d ∧ csum seed+2*dprod seed = k := by decide +kernel
private theorem seed_symbol : jacobiSym (d:ℤ) k = 1 :=
  jacF_sound 512 _ _ _ (by decide +kernel) (by decide +kernel)

private theorem mod4 {u : ℕ} (h : jacobiSym (d:ℤ) k = ZMod.χ₄ (d+k*u:ℕ)) : u%4=3 := by
  rw [seed_symbol, ZMod.χ₄_nat_eq_if_mod_four] at h
  have hL : (d+k*u)%4=1 := by split_ifs at h <;> omega
  have hd : d ≡ 2 [MOD 4] := by decide +kernel
  have hk : k ≡ 1 [MOD 4] := by decide +kernel
  have hc := hd.add (hk.mul (Nat.ModEq.refl u))
  change (d+k*u)%4 = (2+1*u)%4 at hc
  omega

private theorem table : ∀ z u v : Fin 8, u.val%4=3 → v.val%4=3 →
    z.val^2%8 = (5*u.val*v.val+2*(u.val+v.val))%8 → u.val=v.val := by decide +kernel

/-- In the 59-prime seed ending in 271,283, every two-tail extension must have either
two primes congruent to 3 mod 8 or two primes congruent to 7 mod 8. -/
theorem tail_classes {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hU : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hu : u ∉ seed) (hv : v ∉ seed) (hne : u ≠ v) :
    (u%8=3 ∧ v%8=3) ∨ (u%8=7 ∧ v%8=7) := by
  have hswap : P ∪ Q = (seed ∪ {v}) ∪ {u} := by
    rw [hU]; ext x; simp only [mem_union,mem_singleton]; tauto
  have hcu := (TwoTail.original_character hP hQ h hU (by decide +kernel) hu hv hne).2
  have hcv := (TwoTail.original_character hP hQ h hswap (by decide +kernel) hv hu hne.symm).2
  rw [seed_data.2,seed_data.1] at hcu hcv
  have h4u := mod4 (hcu (by decide +kernel))
  have h4v := mod4 (hcv (by decide +kernel))
  have hpall {p : ℕ} (hmem : p ∈ (seed ∪ {u}) ∪ {v}) : p.Prime := by
    rw [← hU] at hmem
    exact (mem_union.mp hmem).elim (hP p) (hQ p)
  have hut : u.Prime := hpall (by simp)
  have hvt : v.Prime := hpall (by simp)
  have hvc : v ∉ seed ∪ {u} := by simp [hv,hne.symm]
  rw [recipSum_eq P hP,recipSum_eq Q hQ] at h
  obtain ⟨h₁,h₂⟩ := solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
      (dprod_pos hP).ne' (dprod_pos hQ).ne' h
  have hh := plus_square (solution_disjoint hP hQ h₂) h₁ h₂
  rw [hU,csum_insert_prime hvc hvt.pos,csum_insert_prime hu hut.pos,
      dprod_insert_prime hvc,dprod_insert_prime hu] at hh
  let z := dprod P + dprod Q
  have hz : z^2=k*u*v+d*(u+v) := by
    rw [← seed_data.2, ← seed_data.1]; dsimp [z]; rw [← hh]; ring
  have hk : k ≡ 5 [MOD 8] := by decide +kernel
  have hd : d ≡ 2 [MOD 8] := by decide +kernel
  have ur := (Nat.mod_modEq u 8).symm
  have vr := (Nat.mod_modEq v 8).symm
  have zr := (Nat.mod_modEq z 8).pow 2
  rw [hz] at zr
  have h8 := zr.trans (((hk.mul ur).mul vr).add (hd.mul (ur.add vr)))
  have ht := table ⟨z%8,by omega⟩ ⟨u%8,by omega⟩ ⟨v%8,by omega⟩ (by dsimp; omega) (by dsimp; omega) h8
  dsimp at ht
  omega

end Erdos307.Next61.Scenario283

#print axioms Erdos307.Next61.Scenario283.tail_classes
