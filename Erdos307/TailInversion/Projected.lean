import Erdos307.LocalAudit.PartitionWindow
import Mathlib.Data.Nat.ModEq

namespace Erdos307.ResidueProjection
open TailCertificate.Local.MassSplit
set_option maxHeartbeats 0

structure Window where
  m : Nat
  f : Nat
  t : Nat
  k : Nat
  e : Nat
  lo : Nat
  hi : Nat

def Window.good (w : Window) (S : Finset Nat) : Bool :=
  let d := dprod S
  let n := csum S
  let s := w.m*w.f
  let z := d*(w.lo+w.e-1)
  let u := d*(w.hi+1)
  decide (0 < s ∧ 0 < w.t ∧ 0 < w.e ∧ S.card ≤ w.e ∧ w.t ≤ w.k ∧
    w.t*n+d ≤ 2*d*w.k ∧ (w.t*n+d)*w.k < d*(w.k^2+w.t^2) ∧
    2*z ≤ s*n ∧ w.t*z*(s*n-z)+(s*d)^2 ≤ w.t*(s*d)^2 ∧ (s*d)^2 ≤ u*(s*n-u))

def residue (w : Window) (p : Nat) := w.m*(w.f%p)/p
def projected (w : Window) (H : Finset Nat) := ∑ p∈H,residue w p

theorem coefficient (w : Window) {p : Nat} (hp : 0<p) :
    (w.m*w.f)/p ≡ residue w p [MOD w.m] := by
  have decomp : w.m*w.f=w.m*(w.f%p)+(w.m*(w.f/p))*p := by
    conv_lhs => rw [← Nat.mod_add_div w.f p]
    ring
  rw [decomp,Nat.add_mul_div_right _ _ hp]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)

theorem weight_mod (w : Window) (H : Finset Nat) (hp : ∀ p∈H,0<p) :
    weight (w.m*w.f) H ≡ projected w H [MOD w.m] := by
  induction H using Finset.induction_on with
  | empty => simp [weight,projected,Nat.ModEq]
  | insert x H h ih =>
    simp only [weight,projected,Finset.sum_insert h]
    exact (coefficient w (hp x (Finset.mem_insert_self ..))).add
      (ih (fun p h => hp p (Finset.mem_insert_of_mem h)))

theorem erased {w : Window} {G H : Finset Nat} (hf : ∀ p∈G,p∣w.f) :
    projected w H=projected w (H\G) := by
  unfold projected
  symm
  apply Finset.sum_subset (Finset.sdiff_subset ..)
  intro p hp hmiss
  have hg : p∈G := by simpa [hp] using hmiss
  simp [residue,Nat.mod_eq_zero_of_dvd (hf p hg)]

/-- The omitted primes can be arbitrarily allocated. Their projected weights vanish. -/
theorem upper_of_empty {S P Q G : Finset Nat} {q : Nat} {w : Window}
    (ok : w.good S=true) (factors : ∀ p∈G,p∣w.f)
    (empty : ∀ H⊆S\G, ∀ z, w.lo≤z → z≤w.hi → ¬(z ≡ projected w H [MOD w.m]))
    (hq : q.Prime) (hf : q∉S) (hp : ∀ p∈P,p.Prime) (hr : ∀ p∈Q,p.Prime)
    (hu : P∪Q=S∪{q}) (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)=1) : q<w.k := by
  obtain ⟨hs,ht,he,hc,htk,h1,h2,h3,h4,h5⟩ := of_decide_eq_true ok
  rcases solution_window hq hf hp hr hu eqn htk h1 h2 hs ht he hc h3 h4 h5 with done|⟨H,hH,lo,hi,_⟩
  · exact done
  · have pos (p : Nat) (h : p∈H) : 0<p := by
      have hh : p∈P∪Q := hu ▸ Finset.mem_union_left _ (hH h)
      exact ((Finset.mem_union.mp hh).elim (hp p) (hr p)).pos
    have e := weight_mod w H pos
    rw [erased factors] at e
    have part : H\G ⊆ S\G := by
      intro p h
      obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨hH hm,hn⟩
    exact False.elim (empty _ part _ lo hi e)

#print axioms upper_of_empty

theorem upper_of_filter {S P Q : Finset Nat} {q : Nat} {w : Window}
    (ok : w.good S=true)
    (no_cycle : ∀ H⊆S, w.lo≤weight (w.m*w.f) H → weight (w.m*w.f) H≤w.hi →
      ∀ z∈({dprod H^2,dprod (S\H)^2} : Finset Nat),
        dprod S^2 ≠ numerator (dprod S) H*(csum S-numerator (dprod S) H)+z*dprod S)
    (hq : q.Prime) (hf : q∉S) (hp : ∀ p∈P,p.Prime) (hr : ∀ p∈Q,p.Prime)
    (hu : P∪Q=S∪{q}) (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)=1) : q<w.k := by
  obtain ⟨hs,ht,he,hc,htk,h1,h2,h3,h4,h5⟩ := of_decide_eq_true ok
  rcases solution_window hq hf hp hr hu eqn htk h1 h2 hs ht he hc h3 h4 h5 with done|⟨H,ss,l,u,z,m,e⟩
  · exact done
  · exact False.elim (no_cycle H ss l u z m e)

#print axioms upper_of_filter
end Erdos307.ResidueProjection
