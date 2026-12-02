import Next61Opp.Scenario283

namespace Erdos307.Next61.Frame283
open Finset Scenario283
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def km : ℕ := k-4*d

/-- Each triple (side, modulus, forbidden residue) discards a full arithmetic progression. -/
def certificates : List (Bool × ℕ × ℕ) :=
  [(true,281,189), (false,277,36), (false,281,269),
   (true,3169,307), (true,2647,331), (true,13523513,347),
   (true,307,52), (true,416452831,367), (true,509,383),
   (false,40883,419), (true,55787,431), (false,607,439),
   (true,251971,443), (true,3907,463), (false,443,24),
   (false,127597,479), (false,839,499)]

def coefficient (side : Bool) : ℕ := if side then k else km

def good (r : Bool × ℕ × ℕ) : Bool :=
  killCheck (coefficient r.1*r.2.2+d) (d*r.2.2) r.2.1 128

private theorem checked : certificates.all good = true := by decide +kernel

theorem transfer {j u r v l : ℕ} {x : ℤ} (hu : u ≡ r [MOD l])
    (ht : killCheck (j*r+d) (d*r) l 128 = true)
    (hx : x^2=((j*u+d:ℕ):ℤ)*v+(d*u:ℕ)) : False := by
  have hm := (hu.mul_left j).add (Nat.ModEq.refl d)
  have hn := hu.mul_left d
  have hc : killCheck (j*u+d) (d*u) l 128 = true := by
    unfold killCheck at ht ⊢
    change (j*u+d)%l=(j*r+d)%l at hm
    change (d*u)%l=(d*r)%l at hn
    rwa [hm,hn]
  exact killCheck_sound hc x v hx

private theorem squares {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hU : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hu : u ∉ seed) (hv : v ∉ seed) (hne : u ≠ v) :
    (∃ x : ℤ, x^2=((k*u+d:ℕ):ℤ)*v+(d*u:ℕ)) ∧
    (∃ y : ℤ, y^2=((km*u+d:ℕ):ℤ)*v+(d*u:ℕ)) := by
  have hdata : dprod seed=d ∧ csum seed+2*dprod seed=k := by decide +kernel
  have hkm : k=km+4*d := by decide +kernel
  have allp {p : ℕ} (hp : p ∈ (seed ∪ {u}) ∪ {v}) : p.Prime := by
    rw [← hU] at hp
    exact (mem_union.mp hp).elim (hP p) (hQ p)
  have hpu : u.Prime := allp (by simp)
  have hpv : v.Prime := allp (by simp)
  have hvc : v ∉ seed ∪ {u} := by simp [hv,hne.symm]
  rw [recipSum_eq P hP,recipSum_eq Q hQ] at h
  obtain ⟨h₁,h₂⟩ := solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
    (dprod_pos hP).ne' (dprod_pos hQ).ne' h
  have hpq := solution_disjoint hP hQ h₂
  have hh := plus_square hpq h₁ h₂
  have hprod := (dprod_union_disjoint hpq).symm
  rw [hU,csum_insert_prime hvc hpv.pos,csum_insert_prime hu hpu.pos,
      dprod_insert_prime hvc,dprod_insert_prime hu] at hh
  rw [hU,dprod_insert_prime hvc,dprod_insert_prime hu,hdata.1] at hprod
  have hplus : (dprod P+dprod Q)^2 = (k*u+d)*v+d*u := by
    rw [← hh,← hdata.2,← hdata.1]; ring
  have hz : ((dprod P:ℤ)+dprod Q)^2 = ((k*u+d:ℕ):ℤ)*v+(d*u:ℕ) := by exact_mod_cast hplus
  refine ⟨⟨_,hz⟩,⟨(dprod P:ℤ)-dprod Q,?_⟩⟩
  have hm : (dprod P:ℤ)*dprod Q=(d:ℤ)*u*v := by exact_mod_cast hprod
  rw [hkm] at hz
  push_cast at hz ⊢
  linear_combination hz - 4*hm

private theorem choose {u v : ℕ} (side : Bool)
    (hs : (∃ x : ℤ, x^2=((k*u+d:ℕ):ℤ)*v+(d*u:ℕ)) ∧
    (∃ y : ℤ, y^2=((km*u+d:ℕ):ℤ)*v+(d*u:ℕ))) :
    ∃ z : ℤ, z^2=((coefficient side*u+d:ℕ):ℤ)*v+(d*u:ℕ) := by
  cases side with
  | false => exact hs.2
  | true => exact hs.1

/-- Every verified residue certificate applies to the original equation, with no bound on either tail. -/
theorem avoid_class {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hU : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hu : u ∉ seed) (hv : v ∉ seed) (hne : u ≠ v) :
    ∀ c : Bool × ℕ × ℕ, good c = true → ¬u ≡ c.2.2 [MOD c.2.1] := by
  intro c hc hur
  obtain ⟨z,hz⟩ := choose c.1 (squares hP hQ h hU hu hv hne)
  exact transfer (j:=coefficient c.1) (u:=u) (r:=c.2.2) (v:=v) (l:=c.2.1) (x:=z) hur hc hz

theorem avoid_progressions {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hU : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hu : u ∉ seed) (hv : v ∉ seed) (hne : u ≠ v) :
    ∀ c ∈ certificates, (¬u ≡ c.2.2 [MOD c.2.1]) ∧ (¬v ≡ c.2.2 [MOD c.2.1]) := by
  have hswap : P ∪ Q = (seed ∪ {v}) ∪ {u} := by
    rw [hU]; ext z; simp only [mem_union,mem_singleton]; tauto
  intro c hc
  have ht : good c = true := (List.all_eq_true (p:=good) (l:=certificates)).mp checked c hc
  exact ⟨avoid_class hP hQ h hU hu hv hne c ht, avoid_class hP hQ h hswap hv hu hne.symm c ht⟩

end Erdos307.Next61.Frame283

#print axioms Erdos307.Next61.Frame283.avoid_progressions
