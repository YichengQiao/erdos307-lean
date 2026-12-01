import Erdos307.TailInversion.Projected
import Mathlib.Data.ZMod.Basic

namespace Erdos307.ResidueProjection
open Finset TailCertificate.Local.MassSplit

/-- Cancel the whole positive product in the public quantized-window identity. -/
theorem terminal_identity {S H : Finset ℕ} {z : ℕ} (hH : H⊆S) (hD : 0<dprod S)
    (he : dprod S^2=numerator (dprod S) H*(csum S-numerator (dprod S) H)+z*dprod S) :
    dprod S=csum H*csum (S\H)+z := by
  let C := S\H
  have dis : Disjoint H C := Finset.disjoint_left.mpr (fun _ h a => (Finset.mem_sdiff.mp a).2 h)
  have hu : H∪C=S := union_sdiff_of_subset hH
  have dp := dprod_union_disjoint dis
  have ns := csum_union_eq dis
  rw [hu] at dp ns
  have hn : numerator (dprod S) H=dprod C*csum H := by
    unfold numerator csum
    rw [dp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hdiv : p∣dprod H := Finset.dvd_prod_of_mem (fun x : Nat => x) hp
    rw [Nat.mul_comm (dprod H) (dprod C),Nat.mul_div_assoc _ hdiv]
  change dprod S=csum H*csum C+z
  apply Nat.eq_of_mul_eq_mul_left hD
  have rest : csum S-numerator (dprod S) H=dprod H*csum C := by rw [ns,hn,Nat.add_sub_cancel_left]
  rw [rest,hn,dp] at he
  rw [dp]
  nlinarith only [he]

/-- The table may work over any modulus whose input denominators have verified inverses. -/
private theorem csum_as_scaled_sum {m : ℕ} (H : Finset ℕ) (inv : ℕ → ZMod m)
    (hi : ∀ p∈H,(p:ZMod m)*inv p=1) :
    (csum H:ZMod m)=(dprod H:ZMod m)*∑ p∈H,inv p := by
  unfold csum
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hd := Nat.div_mul_cancel (Finset.dvd_prod_of_mem (fun x : Nat => x) hp)
  change dprod H / p * p = dprod H at hd
  calc
    ((dprod H/p:Nat):ZMod m) = ((dprod H/p:Nat):ZMod m)*((p:ZMod m)*inv p) := by rw [hi p hp,mul_one]
    _ = (dprod H:ZMod m)*inv p := by rw [←mul_assoc,←Nat.cast_mul,hd]

/-- These are exactly the two tests used at a restored leaf of `lift_window.cpp`.
The second test avoids inversion of the subset product. -/
def goodLeaf {m : ℕ} (d p v total : ZMod m) : Prop :=
  let w := d*(1-v*(total-v))
  w=p^2 ∨ w*p^2=d^2

theorem terminal_rules {m : ℕ} {S H : Finset ℕ} {z : ℕ} (hH : H⊆S) (hD : 0<dprod S)
    (inv : ℕ → ZMod m) (hi : ∀ p∈S,(p:ZMod m)*inv p=1)
    (hz : z∈({dprod H^2,dprod (S\H)^2} : Finset ℕ))
    (eqn : dprod S^2=numerator (dprod S) H*(csum S-numerator (dprod S) H)+z*dprod S) :
    goodLeaf (dprod S:ZMod m) (dprod H) (∑ p∈H,inv p) (∑ p∈S,inv p) := by
  let C := S\H
  have dis : Disjoint H C := Finset.disjoint_left.mpr (fun _ h a => (Finset.mem_sdiff.mp a).2 h)
  have hu : H∪C=S := union_sdiff_of_subset hH
  have prodNat := dprod_union_disjoint dis
  rw [hu] at prodNat
  have prodEq : (dprod S:ZMod m)=(dprod H:ZMod m)*dprod C := by
    simpa only [Nat.cast_mul] using congrArg (fun a : ℕ => (a : ZMod m)) prodNat
  have scaled := csum_as_scaled_sum H inv (fun p hp => hi p (hH hp))
  have scaled' := csum_as_scaled_sum C inv (fun p hp => hi p (Finset.mem_sdiff.mp hp).1)
  have total : ∑ p∈S,inv p = (∑ p∈H,inv p)+(∑ p∈C,inv p) := by rw [←hu,Finset.sum_union dis]
  have raw := terminal_identity hH hD eqn
  have rhs : (dprod S:ZMod m)=(csum H:ZMod m)*csum C+z := by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun a : ℕ => (a : ZMod m)) raw
  have side : (dprod S:ZMod m)*(1-(∑ p∈H,inv p)*((∑ p∈S,inv p)-(∑ p∈H,inv p)))=(z:ZMod m) := by
    rw [prodEq,scaled,scaled'] at rhs
    rw [total,add_sub_cancel_left,prodEq]
    linear_combination rhs
  unfold goodLeaf
  dsimp only
  rw [side]
  rcases Finset.mem_insert.mp hz with first|last
  · left
    rw [first,Nat.cast_pow]
  · right
    have last' : z=dprod C^2 := Finset.mem_singleton.mp last
    rw [last',Nat.cast_pow,prodEq]
    ring

#print axioms terminal_identity
#print axioms terminal_rules

/-- A complete leaf-table rejection gives a strict upper bound for any original solution. -/
theorem upper_of_terminal {m : ℕ} {S P Q : Finset ℕ} {q : ℕ} {w : Window}
    (ok : w.good S=true) (inv : ℕ → ZMod m) (hi : ∀ p∈S,(p:ZMod m)*inv p=1)
    (empty : ∀ H⊆S, w.lo≤weight (w.m*w.f) H → weight (w.m*w.f) H≤w.hi →
      ¬goodLeaf (dprod S:ZMod m) (dprod H) (∑ p∈H,inv p) (∑ p∈S,inv p))
    (hq : q.Prime) (hf : q∉S) (hp : ∀ p∈P,p.Prime) (hr : ∀ p∈Q,p.Prime)
    (hu : P∪Q=S∪{q}) (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)=1) : q<w.k := by
  have hD : 0<dprod S := dprod_pos (fun p inS => by
    have h : p∈P∪Q := hu ▸ Finset.mem_union_left _ inS
    exact (Finset.mem_union.mp h).elim (hp p) (hr p))
  exact upper_of_filter ok (fun H hH l u z hz he =>
    empty H hH l u (terminal_rules hH hD inv hi hz he)) hq hf hp hr hu eqn

#print axioms upper_of_terminal

/-- Integer operations at the terminal callback, with the same nonnegative subtractions
and reductions as the sieve. Inputs can be arbitrary representatives modulo `m`. -/
def leafCheck (m d p v total : ℕ) : Bool :=
  let other := (total+m-v%m)%m
  let inner := (v*other)%m
  let side := (d*((1+m-inner)%m))%m
  let pp := p*p%m
  decide (side=pp ∨ side*pp%m=d*d%m)

theorem leafCheck_of_good {m : ℕ} (hm : 0 < m) (d p v total : ℕ)
    (h : goodLeaf (d:ZMod m) p v total) : leafCheck m d p v total=true := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let other := (total+m-v%m)%m
  let inner := (v*other)%m
  let side := (d*((1+m-inner)%m))%m
  let pp := p*p%m
  have ho : (other:ZMod m)=(total:ZMod m)-v := by
    have hv : v%m≤total+m := by have := Nat.mod_lt v hm; omega
    simp only [other,ZMod.natCast_mod,Nat.cast_sub hv,Nat.cast_add,ZMod.natCast_self,add_zero]
  have hn : (inner:ZMod m)=(v:ZMod m)*((total:ZMod m)-v) := by
    simp only [inner,ZMod.natCast_mod,Nat.cast_mul,ho]
  have hs : (side:ZMod m)=(d:ZMod m)*(1-(v:ZMod m)*((total:ZMod m)-v)) := by
    have hi : inner≤1+m := by have := Nat.mod_lt (v*other) hm; dsimp only [inner]; omega
    simp only [side,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_add,Nat.cast_one,
      ZMod.natCast_self,add_zero,hn]
  have hpp : (pp:ZMod m)=(p:ZMod m)^2 := by simp only [pp,ZMod.natCast_mod,Nat.cast_mul,pow_two]
  apply decide_eq_true
  change side=pp ∨ side*pp%m=d*d%m
  rcases h with h|h
  · left
    rw [←hs,←hpp] at h
    simpa only [ZMod.val_natCast,side,pp,Nat.mod_mod] using congrArg ZMod.val h
  · right
    rw [←hs,←hpp,pow_two] at h
    rw [←Nat.cast_mul,←Nat.cast_mul] at h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h

#print axioms leafCheck_of_good

/-- Interface for a table that stores reduced natural-number products and sums. -/
theorem upper_of_checked_leaves {m : ℕ} (hm : 0 < m) {S P Q : Finset ℕ} {q : ℕ}
    {w : Window} (ok : w.good S=true) (inv : ℕ → ℕ)
    (hi : ∀ p∈S,(p:ZMod m)*(inv p:ZMod m)=1)
    (empty : ∀ H⊆S, w.lo≤weight (w.m*w.f) H → weight (w.m*w.f) H≤w.hi →
      leafCheck m (dprod S%m) (dprod H%m) ((∑ p∈H,inv p)%m) ((∑ p∈S,inv p)%m)=false)
    (hq : q.Prime) (hf : q∉S) (hp : ∀ p∈P,p.Prime) (hr : ∀ p∈Q,p.Prime)
    (hu : P∪Q=S∪{q}) (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)=1) : q<w.k := by
  apply upper_of_terminal ok (fun p => (inv p:ZMod m)) hi _ hq hf hp hr hu eqn
  intro H ss l u hg
  have pass := leafCheck_of_good hm (dprod S%m) (dprod H%m) ((∑ p∈H,inv p)%m)
    ((∑ p∈S,inv p)%m) (by simpa only [ZMod.natCast_mod,Nat.cast_sum] using hg)
  rw [empty H ss l u] at pass
  contradiction

#print axioms upper_of_checked_leaves
end Erdos307.ResidueProjection
