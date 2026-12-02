import Frame5.Negatives
import Frame5.Row311
import Frame5.Row487
import Frame5.Row587
import Frame5.Row607
import Frame5.Row631
import Frame5.Row719
import Frame5.Row727
import Frame5.Row859
import Frame5.Row1223
import Frame5.Row1307
import Frame5.Row1451
import Frame5.Row1487

namespace Erdos307.Next61.FrameFive
open Finset Scenario283 Frame283 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def grids : List ℕ := [311, 487, 587, 607, 631, 719, 727, 859, 1223, 1307, 1451, 1487]
def pending : List ℕ := [1087, 1471]

private theorem grid_rows {u : ℕ} (h : u ∈ grids) : excluded u := by
  simp only [grids,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row311
  · exact row487
  · exact row587
  · exact row607
  · exact row631
  · exact row719
  · exact row727
  · exact row859
  · exact row1223
  · exact row1307
  · exact row1451
  · exact row1487

private def covered (u : ℕ) := (negatives.map Prod.fst).contains u || grids.contains u || pending.contains u
private theorem table : ∀ i : Fin 1501, i.val.Prime → 271 < i.val → i.val≠283 → i.val%4=3 → covered i.val = true := by
  decide +kernel

theorem small_end {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hu : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hur : u ∉ seed) (hvr : v ∉ seed)
    (hne : u ≠ v) (hsmall : u ≤ 1500) : u ∈ pending := by
  have hpu : u.Prime := by
    have hm : u ∈ P ∪ Q := hu ▸ (by simp)
    exact (mem_union.mp hm).elim (hP _) (hQ _)
  have low : 271<u := by
    by_contra! low
    apply hur; apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hpu⟩
  have hc := tail_classes hP hQ h hu hur hvr hne
  have fresh : u≠283 := by rintro rfl; exact hur (by simp [seed])
  have ht := table ⟨u,by omega⟩ hpu low fresh (by change u%4=3; omega)
  change covered u=true at ht
  simp only [covered,Bool.or_eq_true,List.contains_iff_mem] at ht
  rcases ht with (h₁|h₂)|h₃
  · exact False.elim (original hP hQ hu hur hvr hne (negative_rows h₁) h)
  · exact False.elim (original hP hQ hu hur hvr hne (grid_rows h₂) h)
  · exact h₃

theorem both_above {P Q : Finset ℕ} {u v : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (h : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (hu : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hur : u ∉ seed) (hvr : v ∉ seed)
    (hne : u ≠ v) : 1086<u ∧ 1086<v := by
  have swap : P ∪ Q = (seed ∪ {v}) ∪ {u} := by
    rw [hu]; ext z; simp only [mem_union,mem_singleton]; tauto
  have bound : ∀ x ∈ pending, 1086<x := by decide +kernel
  constructor
  · by_contra! hl
    exact (Nat.not_lt.mpr hl) (bound _ (small_end hP hQ h hu hur hvr hne (by omega)))
  · by_contra! hl
    exact (Nat.not_lt.mpr hl) (bound _ (small_end hP hQ h swap hvr hur hne.symm (by omega)))

end Erdos307.Next61.FrameFive

