import Erdos307.TailInversion.Terminal
import Erdos307.TailAudit.StripInput
import Erdos307.Sixty

namespace Erdos307.TwoDomain
open Finset ResidueProjection TailCertificate.Local.MassSplit

structure Row where
  id : Nat
  pool : List Nat
  lo : Nat
  hi : Nat

def base (r : Row) := (forced39++r.pool).toFinset
def cut : Nat := 10^13
def modulus : Nat := 2147483629
def win (r : Row) : Window := ⟨2^62,2310,cut/3,cut,59,r.lo,r.hi⟩
def plus (r : Row) := csum (base r)+2*dprod (base r)
def minus (r : Row) := csum (base r)-2*dprod (base r)

def ready (r : Row) (v : Nat → Nat) : Bool :=
  (win r).good (base r) && decide (plus r=minus r+4*dprod (base r)) &&
    (forced39++r.pool).all (fun p => decide ((p:ZMod modulus)*(v p:ZMod modulus)=1))

/-- Both arithmetic obligations are statements over finite search spaces. -/
def Lower (r : Row) : Prop := ∀ q≤cut, q.Prime → q∉base r →
  (Nat.sqrt (plus r*q+dprod (base r)))^2≠plus r*q+dprod (base r) ∨
  (Nat.sqrt (minus r*q+dprod (base r)))^2≠minus r*q+dprod (base r)

def Upper (r : Row) (v : Nat → Nat) : Prop := ∀ H⊆base r,
  r.lo≤weight (2^62*2310) H → weight (2^62*2310) H≤r.hi →
  leafCheck modulus (dprod (base r)%modulus) (dprod H%modulus)
    ((∑ p∈H,v p)%modulus) ((∑ p∈base r,v p)%modulus)=false

theorem excludes {r : Row} {v : Nat → Nat} (ok : ready r v=true)
    (small : Lower r) (large : Upper r v)
    {q : ℕ} (qp : q.Prime) (fresh : q∉base r) {P Q : Finset ℕ}
    (hp : ∀ p∈P,p.Prime) (hq : ∀ p∈Q,p.Prime) (hu : P∪Q=base r∪{q}) :
    (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)≠1 := by
  intro eqn
  obtain ⟨⟨window,_coeff⟩,inv⟩ := by simpa only [ready,Bool.and_eq_true] using ok
  have units : ∀ p∈base r,(p:ZMod modulus)*(v p:ZMod modulus)=1 := fun p h =>
    of_decide_eq_true (List.all_eq_true.mp inv p (List.mem_toFinset.mp h))
  have cap := upper_of_checked_leaves (by decide : 0 < modulus) window v units large qp fresh hp hq hu eqn
  have prime (p : Nat) (h : p∈base r) : p.Prime := by
    have mem : p∈P∪Q := hu ▸ Finset.mem_union_left _ h
    exact (Finset.mem_union.mp mem).elim (hp p) (hq p)
  obtain ⟨_,x,y,_,hx,hy⟩ := TailCertificate.StripInput.of_product prime qp fresh hp hq hu
    rfl (rfl : csum (base r)+2*dprod (base r)=plus r) (of_decide_eq_true _coeff) eqn
  rcases small q (Nat.le_of_lt cap) qp fresh with a|b
  · change x*x=plus r*q+dprod (base r) at hx
    exact a (by rw [←hx,Nat.sqrt_eq,pow_two])
  · exact b (by rw [←hy,Nat.sqrt_eq,pow_two])

#print axioms excludes
end Erdos307.TwoDomain
