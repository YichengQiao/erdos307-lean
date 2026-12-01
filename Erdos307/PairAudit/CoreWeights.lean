import Erdos307.PairAudit.RunnerBound
import Erdos307.PairNecessary

namespace PairBits.CoreSearch
open Erdos307 Finset

def unit : Nat := 2^120
def atom (p : Nat) := unit/p
def weight (S : Finset Nat) := ∑ p ∈ S, atom p

private theorem atom_bounds {p : Nat} (hp : 0 < p) :
    (atom p : ℚ) ≤ (unit:ℚ)*(p:ℚ)⁻¹ ∧ (unit:ℚ)*(p:ℚ)⁻¹ < (atom p : ℚ)+1 := by
  rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp),div_lt_iff₀ (by exact_mod_cast hp)]
  constructor
  · exact_mod_cast (Nat.div_mul_le_self unit p)
  · have he := Nat.div_add_mod unit p
    have hr := Nat.mod_lt unit hp
    have h : unit < (unit/p+1)*p := by nlinarith only [he,hr]
    exact_mod_cast h

theorem mass_lower (S : Finset Nat) (hp : ∀ p ∈ S,0 < p) :
    (weight S : ℚ) ≤ (unit:ℚ)*mass S := by
  unfold weight mass
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun p h => (atom_bounds (hp p h)).1)

theorem mass_upper (S : Finset Nat) (hne : S.Nonempty) (hp : ∀ p ∈ S,0 < p) :
    (unit:ℚ)*mass S < (weight S : ℚ)+S.card := by
  unfold weight mass
  push_cast
  rw [Finset.mul_sum]
  have hh := Finset.sum_lt_sum_of_nonempty hne (fun p h => (atom_bounds (hp p h)).2)
  simpa [Finset.sum_add_distrib] using hh

theorem weight_erase {U : Finset Nat} {m : Nat} (hm : m ∈ U) :
    weight (U.erase m)+atom m=weight U := Finset.sum_erase_add _ _ hm

/-- Necessary integer filters at every genuine pair-sector leaf. The cap for m
is only applied under its positive-denominator hypothesis. -/
theorem leaf_bounds {U : Finset Nat} (hp : ∀ p ∈ U,p.Prime) (h60 : U.card=60)
    (h2 : 2 ≤ mass U) {m r : Nat} (hm : m ∈ U) (hr : r ∈ U.erase m) (hrm : r < m)
    (hsub : mass (U.erase m) < 2) :
    let C := (U.erase m).erase r
    let w := weight C+atom r
    w < 2*unit ∧ 2*unit < w+atom r+60 ∧
      (∀ B < m, 2*unit < w+atom (B+1)+60) ∧
      (0 < 2*unit-w-59 → m ≤ unit/(2*unit-w-59)) := by
  dsimp only
  rw [weight_erase hr]
  have hs : ∀ p ∈ U.erase m, 0 < p := fun p h => (hp p (Finset.mem_of_mem_erase h)).pos
  have hu : ∀ p ∈ U, 0 < p := fun p h => (hp p h).pos
  have hunit : (0:ℚ) < unit := by decide
  have htop := mass_upper U ⟨m,hm⟩ hu
  rw [h60] at htop
  have hcore := mass_lower (U.erase m) hs
  have hlow : weight (U.erase m) < 2*unit := by
    have : ((weight (U.erase m) : Nat):ℚ) < 2*(unit:ℚ) := by nlinarith only [hcore,mul_lt_mul_of_pos_left hsub hunit]
    exact_mod_cast this
  have hsum : 2*unit < weight U+60 := by
    have hh : (2:ℚ)*(unit:ℚ) < (weight U : ℚ)+60 := by
      norm_num at htop
      nlinarith only [htop,mul_le_mul_of_nonneg_left h2 hunit.le]
    exact_mod_cast hh
  rw [←weight_erase hm] at hsum
  have hanti {a b : Nat} (ha : 0 < a) (hab : a ≤ b) : atom b ≤ atom a := Nat.div_le_div_left hab ha
  refine ⟨hlow,by have := hanti (hs r hr) hrm.le; omega,?_,?_⟩
  · intro B hB
    have hfloor : atom m ≤ atom (B+1) := hanti (Nat.succ_pos B) hB
    omega
  · intro hdelta
    have hq : 2*unit-weight (U.erase m)-59 ≤ unit/m := by change _ ≤ atom m; omega
    apply (Nat.le_div_iff_mul_le hdelta).mpr
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (hu m hm)).mp hq

#print axioms leaf_bounds
end PairBits.CoreSearch
