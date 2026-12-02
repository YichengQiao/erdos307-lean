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
private theorem candidates_275 : ∀ j : Fin 16,
    covered (275 + 4*j.val) = true ∨ ¬(275 + 4*j.val).Prime ∨
    275 + 4*j.val = 283 := by decide +kernel

private theorem candidates_339 : ∀ j : Fin 16,
    covered (339 + 4*j.val) = true ∨ ¬(339 + 4*j.val).Prime ∨
    339 + 4*j.val = 283 := by decide +kernel

private theorem candidates_403 : ∀ j : Fin 16,
    covered (403 + 4*j.val) = true ∨ ¬(403 + 4*j.val).Prime ∨
    403 + 4*j.val = 283 := by decide +kernel

private theorem candidates_467 : ∀ j : Fin 16,
    covered (467 + 4*j.val) = true ∨ ¬(467 + 4*j.val).Prime ∨
    467 + 4*j.val = 283 := by decide +kernel

private theorem candidates_531 : ∀ j : Fin 16,
    covered (531 + 4*j.val) = true ∨ ¬(531 + 4*j.val).Prime ∨
    531 + 4*j.val = 283 := by decide +kernel

private theorem candidates_595 : ∀ j : Fin 16,
    covered (595 + 4*j.val) = true ∨ ¬(595 + 4*j.val).Prime ∨
    595 + 4*j.val = 283 := by decide +kernel

private theorem candidates_659 : ∀ j : Fin 16,
    covered (659 + 4*j.val) = true ∨ ¬(659 + 4*j.val).Prime ∨
    659 + 4*j.val = 283 := by decide +kernel

private theorem candidates_723 : ∀ j : Fin 16,
    covered (723 + 4*j.val) = true ∨ ¬(723 + 4*j.val).Prime ∨
    723 + 4*j.val = 283 := by decide +kernel

private theorem candidates_787 : ∀ j : Fin 16,
    covered (787 + 4*j.val) = true ∨ ¬(787 + 4*j.val).Prime ∨
    787 + 4*j.val = 283 := by decide +kernel

private theorem candidates_851 : ∀ j : Fin 16,
    covered (851 + 4*j.val) = true ∨ ¬(851 + 4*j.val).Prime ∨
    851 + 4*j.val = 283 := by decide +kernel

private theorem candidates_915 : ∀ j : Fin 16,
    covered (915 + 4*j.val) = true ∨ ¬(915 + 4*j.val).Prime ∨
    915 + 4*j.val = 283 := by decide +kernel

private theorem candidates_979 : ∀ j : Fin 16,
    covered (979 + 4*j.val) = true ∨ ¬(979 + 4*j.val).Prime ∨
    979 + 4*j.val = 283 := by decide +kernel

private theorem candidates_1043 : ∀ j : Fin 16,
    covered (1043 + 4*j.val) = true ∨ ¬(1043 + 4*j.val).Prime ∨
    1043 + 4*j.val = 283 := by decide +kernel

private theorem candidates_1107 : ∀ j : Fin 16,
    covered (1107 + 4*j.val) = true ∨ ¬(1107 + 4*j.val).Prime ∨
    1107 + 4*j.val = 283 := by decide +kernel

private theorem candidates_1171 : ∀ j : Fin 16,
    covered (1171 + 4*j.val) = true ∨ ¬(1171 + 4*j.val).Prime ∨
    1171 + 4*j.val = 283 := by decide +kernel

private theorem candidates_1235 : ∀ j : Fin 16,
    covered (1235 + 4*j.val) = true ∨ ¬(1235 + 4*j.val).Prime ∨
    1235 + 4*j.val = 283 := by decide +kernel

private theorem candidates_1299 : ∀ j : Fin 16,
    covered (1299 + 4*j.val) = true ∨ ¬(1299 + 4*j.val).Prime ∨
    1299 + 4*j.val = 283 := by decide +kernel

private theorem candidates_1363 : ∀ j : Fin 16,
    covered (1363 + 4*j.val) = true ∨ ¬(1363 + 4*j.val).Prime ∨
    1363 + 4*j.val = 283 := by decide +kernel

private theorem candidates_1427 : ∀ j : Fin 16,
    covered (1427 + 4*j.val) = true ∨ ¬(1427 + 4*j.val).Prime ∨
    1427 + 4*j.val = 283 := by decide +kernel

private theorem candidates_1491 : ∀ j : Fin 3,
    covered (1491 + 4*j.val) = true ∨ ¬(1491 + 4*j.val).Prime ∨
    1491 + 4*j.val = 283 := by decide +kernel

private theorem table : ∀ i : Fin 1501, i.val.Prime → 271 < i.val → i.val≠283 → i.val%4=3 → covered i.val = true := by
  intro i hp low fresh mod4
  have hmax := i.isLt
  have hmin : 275 ≤ i.val := by omega
  by_cases h915 : i.val < 915
  ·
    by_cases h595 : i.val < 595
    ·
      by_cases h403 : i.val < 403
      ·
        by_cases h339 : i.val < 339
        ·
          let j : Fin 16 := ⟨(i.val - 275) / 4, by omega⟩
          have key : 275 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_275 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
        ·
          let j : Fin 16 := ⟨(i.val - 339) / 4, by omega⟩
          have key : 339 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_339 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
      ·
        by_cases h467 : i.val < 467
        ·
          let j : Fin 16 := ⟨(i.val - 403) / 4, by omega⟩
          have key : 403 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_403 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
        ·
          by_cases h531 : i.val < 531
          ·
            let j : Fin 16 := ⟨(i.val - 467) / 4, by omega⟩
            have key : 467 + 4*j.val = i.val := by dsimp [j]; omega
            have hit := candidates_467 j
            rw [key] at hit
            exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
          ·
            let j : Fin 16 := ⟨(i.val - 531) / 4, by omega⟩
            have key : 531 + 4*j.val = i.val := by dsimp [j]; omega
            have hit := candidates_531 j
            rw [key] at hit
            exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
    ·
      by_cases h723 : i.val < 723
      ·
        by_cases h659 : i.val < 659
        ·
          let j : Fin 16 := ⟨(i.val - 595) / 4, by omega⟩
          have key : 595 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_595 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
        ·
          let j : Fin 16 := ⟨(i.val - 659) / 4, by omega⟩
          have key : 659 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_659 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
      ·
        by_cases h787 : i.val < 787
        ·
          let j : Fin 16 := ⟨(i.val - 723) / 4, by omega⟩
          have key : 723 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_723 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
        ·
          by_cases h851 : i.val < 851
          ·
            let j : Fin 16 := ⟨(i.val - 787) / 4, by omega⟩
            have key : 787 + 4*j.val = i.val := by dsimp [j]; omega
            have hit := candidates_787 j
            rw [key] at hit
            exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
          ·
            let j : Fin 16 := ⟨(i.val - 851) / 4, by omega⟩
            have key : 851 + 4*j.val = i.val := by dsimp [j]; omega
            have hit := candidates_851 j
            rw [key] at hit
            exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
  ·
    by_cases h1235 : i.val < 1235
    ·
      by_cases h1043 : i.val < 1043
      ·
        by_cases h979 : i.val < 979
        ·
          let j : Fin 16 := ⟨(i.val - 915) / 4, by omega⟩
          have key : 915 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_915 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
        ·
          let j : Fin 16 := ⟨(i.val - 979) / 4, by omega⟩
          have key : 979 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_979 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
      ·
        by_cases h1107 : i.val < 1107
        ·
          let j : Fin 16 := ⟨(i.val - 1043) / 4, by omega⟩
          have key : 1043 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_1043 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
        ·
          by_cases h1171 : i.val < 1171
          ·
            let j : Fin 16 := ⟨(i.val - 1107) / 4, by omega⟩
            have key : 1107 + 4*j.val = i.val := by dsimp [j]; omega
            have hit := candidates_1107 j
            rw [key] at hit
            exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
          ·
            let j : Fin 16 := ⟨(i.val - 1171) / 4, by omega⟩
            have key : 1171 + 4*j.val = i.val := by dsimp [j]; omega
            have hit := candidates_1171 j
            rw [key] at hit
            exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
    ·
      by_cases h1363 : i.val < 1363
      ·
        by_cases h1299 : i.val < 1299
        ·
          let j : Fin 16 := ⟨(i.val - 1235) / 4, by omega⟩
          have key : 1235 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_1235 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
        ·
          let j : Fin 16 := ⟨(i.val - 1299) / 4, by omega⟩
          have key : 1299 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_1299 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
      ·
        by_cases h1427 : i.val < 1427
        ·
          let j : Fin 16 := ⟨(i.val - 1363) / 4, by omega⟩
          have key : 1363 + 4*j.val = i.val := by dsimp [j]; omega
          have hit := candidates_1363 j
          rw [key] at hit
          exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
        ·
          by_cases h1491 : i.val < 1491
          ·
            let j : Fin 16 := ⟨(i.val - 1427) / 4, by omega⟩
            have key : 1427 + 4*j.val = i.val := by dsimp [j]; omega
            have hit := candidates_1427 j
            rw [key] at hit
            exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)
          ·
            let j : Fin 3 := ⟨(i.val - 1491) / 4, by omega⟩
            have key : 1491 + 4*j.val = i.val := by dsimp [j]; omega
            have hit := candidates_1491 j
            rw [key] at hit
            exact hit.elim id (fun no => (no.elim (fun h => h hp) fresh).elim)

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

