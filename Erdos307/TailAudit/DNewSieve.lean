import Erdos307.TailAudit.CRT
import Erdos307.TailAudit.SieveTables

namespace TailCertificate.DNewSieve

variable (tables : List (Nat × Nat))

def sieveStep (a b d cap m r k : Nat) : Bool :=
  let v := k*m+r
  let q := (v*v-d)/a
  decide (cap ≤ v ∨ v*v ≠ a*q+d) || !(tables.all (allowed (b*q+d)))

def sieveGrid (a b d cap m : Nat) (rs : List Nat) : Bool :=
  rs.all fun r => (List.range (cap/m+1)).all (sieveStep tables a b d cap m r)

theorem sieveGrid_sound (hT : tables.all coversSquares=true) {a b d cap m r q x y : Nat} {rs : List Nat}
    (ha : 0<a) (hx : x<cap) (hroot : r=x%m) (hr : r ∈ rs)
    (hg : sieveGrid tables a b d cap m rs = true) (he : x*x=a*q+d) : y*y≠b*q+d := by
  intro hy
  have hk : x/m < cap/m+1 := by
    apply Nat.lt_succ_of_le
    exact Nat.div_le_div_right hx.le
  subst r
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hg _ hr) (x/m) (List.mem_range.mpr hk)
  have hv : x/m*m+x%m=x := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have hq : (x*x-d)/a=q := by rw [he,Nat.add_sub_cancel,Nat.mul_div_cancel_left q ha]
  have htab : tables.all (allowed (b*q+d)) = true := by
    apply List.all_eq_true.mpr
    intro t ht
    rw [← hy]
    exact square_allowed (List.all_eq_true.mp hT _ ht) _
  unfold sieveStep at ht
  dsimp only at ht
  rw [hv,hq] at ht
  simp [he,Nat.not_le.mpr hx,htab] at ht

theorem sievePlus (hT : tables.all coversSquares=true) {A B d : Nat} {fs : List Factor}
    (hpr : ∀ f ∈ fs,f.p.Prime) (hc : (assemble d fs).2=true) (hm : (assemble d fs).1.modulus=A)
    (hA : 0<A) (hg : sieveGrid tables A B d A A (assemble d fs).1.roots=true)
    (q : Nat) : ¬ NatTail A B d q := by
  rintro ⟨x,y,hx,he,hy⟩
  have h := assemble_complete hpr hc x
  rw [hm] at h
  exact sieveGrid_sound tables hT hA hx rfl (h (square_residue (dvd_refl A) he)) hg he hy

theorem sieveMinus (hT : tables.all coversSquares=true) {A B d cap : Nat} {fs : List Factor}
    (hpr : ∀ f ∈ fs,f.p.Prime) (hc : (assemble d fs).2=true) (hm : (assemble d fs).1.modulus=B)
    (hB : 0<B) (hcap : B*A+d < cap*cap)
    (hg : sieveGrid tables B A d cap B (assemble d fs).1.roots=true)
    (q : Nat) : ¬ NatTail A B d q := by
  rintro ⟨x,y,hx,he,hy⟩
  have h := assemble_complete hpr hc y
  rw [hm] at h
  exact sieveGrid_sound tables hT hB (other_lt hx he hy hcap) rfl
    (h (square_residue (dvd_refl B) hy)) hg hy he

def tables281 : List (Nat × Nat) := TailCertificate.sieveTables ++ [(281,3335512621666647477180763715801135334944612684158658211820507123833350750386829871031)]

theorem tables281_ok : tables281.all coversSquares = true := by
  rw [tables281,List.all_append,TailCertificate.sieveTables_ok]
  decide +kernel

#print axioms sievePlus
#print axioms sieveMinus
end TailCertificate.DNewSieve
