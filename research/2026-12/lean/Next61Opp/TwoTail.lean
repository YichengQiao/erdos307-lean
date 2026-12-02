import Next61Opp.Symbol
import Erdos307.Lvl60Factor

namespace Erdos307.Next61.TwoTail
open Finset

/-- The single square for the full support already determines the character after removing
any two odd primes. The integer k may be composite. -/
theorem norm_character {d k u v z : ℕ} (hd : Even d) (hk : Odd k) (hu : Odd u)
    (hdk : d.Coprime k) (hud : u.Coprime d)
    (hz : z^2=k*u*v+d*(u+v)) :
    (k%4=3 → jacobiSym (d:ℤ) k = 1) ∧
    (k%4=1 → jacobiSym (d:ℤ) k = ZMod.χ₄ (d+k*u : ℕ)) := by
  let L := d+k*u
  have hL : Odd L := hd.add_odd (hk.mul hu)
  have hkL : k.Coprime L := (Nat.coprime_add_mul_left_right k d u).mpr hdk.symm
  have huL : u.Coprime L := (Nat.coprime_add_mul_right_right u d k).mpr hud
  have hkL' : (-(k:ℤ)).gcd L = 1 := by simpa using hkL.gcd_eq_one
  have huL' : (u:ℤ).gcd L = 1 := huL
  have hz' : (z:ℤ)^2=(k:ℤ)*u*v+(d:ℤ)*(u+v) := by exact_mod_cast hz
  have hmod : (z:ℤ)^2 ≡ -(k:ℤ)*(u:ℤ)^2 [ZMOD L] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((u:ℤ)+v), ?_⟩
    dsimp [L]
    linear_combination -hz'
  have he := jacobiSym.mod_left' hmod
  rw [jacobiSym.pow_left, jacobiSym.mul_left, jacobiSym.sq_one' huL', mul_one] at he
  have hchar : jacobiSym (-(k:ℤ)) L = 1 := by
    rcases jacobiSym.eq_one_or_neg_one hkL' with h | h
    · exact h
    · nlinarith only [he,h,sq_nonneg (jacobiSym (z:ℤ) L)]
  have hr : (L:ℤ) ≡ (d:ℤ) [ZMOD k] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(u:ℤ),?_⟩
    dsimp [L]; ring
  have hbase := jacobiSym.mod_left' hr
  constructor
  · intro h3
    rw [Opposite.negative_reciprocity h3 hL, hbase] at hchar
    exact hchar
  · intro h1
    rw [jacobiSym.neg _ hL, jacobiSym.quadratic_reciprocity_one_mod_four h1 hL, hbase] at hchar
    change jacobiSym (d:ℤ) k = ZMod.χ₄ (L:ℕ)
    rw [ZMod.χ₄_nat_eq_if_mod_four, Nat.odd_iff.mp hL] at hchar ⊢
    split_ifs at hchar ⊢ <;> linarith

/-- Original prime-reciprocal equation with arbitrary placement of both removed primes. -/
theorem original_character {P Q S : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hU : P ∪ Q = (S ∪ {u}) ∪ {v}) (h2 : 2 ∈ S)
    (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v) :
    let d := dprod S
    let k := csum S+2*d
    (k%4=3 → jacobiSym (d:ℤ) k = 1) ∧
    (k%4=1 → jacobiSym (d:ℤ) k = ZMod.χ₄ (d+k*u : ℕ)) := by
  have hall (p : ℕ) (hp : p ∈ (S ∪ {u}) ∪ {v}) : p.Prime := by
    rw [← hU] at hp
    exact (mem_union.mp hp).elim (hP p) (hQ p)
  have hS (p : ℕ) (hp : p ∈ S) := hall p (mem_union_left _ (mem_union_left _ hp))
  have hpu : u.Prime := hall u (by simp)
  have hpv : v.Prime := hall v (by simp)
  have hvc : v ∉ S ∪ {u} := by simp [hv,Ne.symm hne]
  rw [recipSum_eq P hP,recipSum_eq Q hQ] at h
  obtain ⟨h₁,h₂⟩ := solution_structure (rigidity_coprime P hP) (rigidity_coprime Q hQ)
    (dprod_pos hP).ne' (dprod_pos hQ).ne' h
  have hh := plus_square (solution_disjoint hP hQ h₂) h₁ h₂
  rw [hU,csum_insert_prime hvc hpv.pos,csum_insert_prime hu hpu.pos,
      dprod_insert_prime hvc,dprod_insert_prime hu] at hh
  have hz : (dprod P+dprod Q)^2 = (csum S+2*dprod S)*u*v+dprod S*(u+v) := by
    rw [← hh]; ring
  have hdu : u.Coprime (dprod S) := by
    unfold dprod
    exact Nat.Coprime.prod_right fun s hs =>
      (Nat.coprime_primes hpu (hS s hs)).mpr (fun e => hu (e ▸ hs))
  have he : Even (dprod S) := even_iff_two_dvd.mpr (Finset.dvd_prod_of_mem _ h2)
  exact norm_character he ((csum_odd_of_two_mem hS h2).add_even (even_two_mul _))
    (hpu.odd_of_ne_two (fun e => hu (e ▸ h2))) (coprime_A_D hS).symm hdu hz

end Erdos307.Next61.TwoTail

#print axioms Erdos307.Next61.TwoTail.norm_character
#print axioms Erdos307.Next61.TwoTail.original_character
