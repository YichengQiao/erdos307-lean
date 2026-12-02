import Erdos307.TailAudit.PrimeGrid
import Mathlib.Data.Nat.ModEq

namespace TailCertificate

/-- A proposed root modulo a prime and an inverse of the previously assembled
modulus modulo this prime. All computed CRT values are checked on both sides. -/
structure Factor where
  p : Nat
  r : Nat
  inv : Nat

structure Classes where
  modulus : Nat
  roots : List Nat

def combineValue (m : Nat) (f : Factor) (u v : Nat) : Nat :=
  u + m * (((v + f.p - u % f.p) * f.inv) % f.p)

def combine (c : Classes) (f : Factor) : Classes :=
  let rs := [f.r, f.p - f.r]
  ⟨c.modulus * f.p, c.roots.flatMap (fun u => rs.map (combineValue c.modulus f u))⟩

def goodStep (d : Nat) (c : Classes) (f : Factor) : Bool :=
  decide (c.modulus.Coprime f.p ∧ 0 < f.r ∧ f.r < f.p ∧
    f.r*f.r % f.p = d % f.p) &&
  c.roots.all fun u => [f.r,f.p-f.r].all fun v =>
    let x := combineValue c.modulus f u v
    decide (x < c.modulus*f.p ∧ x % c.modulus = u ∧ x % f.p = v)

def complete (d : Nat) (c : Classes) : Prop :=
  ∀ x, x*x ≡ d [MOD c.modulus] → x % c.modulus ∈ c.roots

theorem complete_step {c : Classes} {f : Factor} {d : Nat} (hc : complete d c)
    (hp : f.p.Prime) (hg : goodStep d c f = true) : complete d (combine c f) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hcop,hr,hlt,hr2⟩ := of_decide_eq_true h₁
  intro x hx
  change x*x ≡ d [MOD c.modulus * f.p] at hx
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hx
  have hu := hc x h.1
  have hv := prime_classes hp hr hlt hr2 h.2
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h₂ _ hu) _ hv
  obtain ⟨hb,hleft,hright⟩ := of_decide_eq_true hh
  let v := combineValue c.modulus f (x % c.modulus) (x % f.p)
  change v < c.modulus * f.p at hb
  have he : x ≡ v [MOD c.modulus * f.p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hleft.symm,hright.symm⟩
  have hv' : x % (c.modulus*f.p) = v := Eq.trans he (Nat.mod_eq_of_lt hb)
  change x % (c.modulus*f.p) ∈ c.roots.flatMap _
  rw [hv']
  exact List.mem_flatMap.mpr ⟨_, hu, List.mem_map.mpr ⟨_, hv, rfl⟩⟩

def unitClasses : Classes := ⟨1,[0]⟩

def assemble (d : Nat) : List Factor → Classes × Bool
  | [] => (unitClasses, true)
  | f::fs =>
    let prev := assemble d fs
    (combine prev.1 f, prev.2 && goodStep d prev.1 f)

theorem assemble_complete {d : Nat} {fs : List Factor}
    (hpr : ∀ f ∈ fs, f.p.Prime) (hg : (assemble d fs).2 = true) :
    complete d (assemble d fs).1 := by
  induction fs with
  | nil => intro x _; exact List.mem_singleton.mpr (Nat.mod_one x)
  | cons f fs ih =>
    obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp hg
    apply complete_step (ih (fun a ha => hpr a (by simp [ha])) ht) (hpr f (by simp)) hs

/-- A single factor certificate works for either square. -/
theorem factored_grid {d a b cap q x y : Nat} {fs : List Factor}
    (hpr : ∀ f ∈ fs, f.p.Prime) (hg : (assemble d fs).2 = true)
    (ha : 0 < a) (hm : (assemble d fs).1.modulus ∣ a) (hx : x < cap)
    (hgrid : gridOK a b d cap (assemble d fs).1.modulus (assemble d fs).1.roots = true)
    (he : x*x = a*q+d) : y*y ≠ b*q+d :=
  grid_sound ha hx (assemble_complete hpr hg x (square_residue hm he)) hgrid he

theorem factored_plus_excludes {A B d : Nat} {fs : List Factor}
    (hp : ∀ f ∈ fs, f.p.Prime) (hg : (assemble d fs).2 = true) (ha : 0 < A)
    (hm : (assemble d fs).1.modulus = A)
    (hc : gridOK A B d A (assemble d fs).1.modulus (assemble d fs).1.roots = true)
    (q : Nat) : ¬ NatTail A B d q := by
  rintro ⟨x,y,hx,he,hy⟩
  exact factored_grid hp hg ha (hm ▸ dvd_refl A) hx hc he hy

theorem factored_minus_excludes {A B d cap : Nat} {fs : List Factor}
    (hp : ∀ f ∈ fs, f.p.Prime) (hg : (assemble d fs).2 = true) (hb : 0 < B)
    (hm : (assemble d fs).1.modulus = B) (hcap : B*A+d < cap*cap)
    (hc : gridOK B A d cap (assemble d fs).1.modulus (assemble d fs).1.roots = true)
    (q : Nat) : ¬ NatTail A B d q := by
  rintro ⟨x,y,hx,he,hy⟩
  exact factored_grid hp hg hb (hm ▸ dvd_refl B) (other_lt hx he hy hcap) hc hy he

end TailCertificate


