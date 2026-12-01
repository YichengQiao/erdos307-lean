import Erdos307.LocalAudit.Local
import Erdos307.Lvl60Factor

namespace TailCertificate.Local
open Erdos307

private theorem ordered_partition {S P Q : Finset Nat} {q : Nat} (hq : q.Prime) (hqS : q ∉ S)
    (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime) (hu : P ∪ Q = S ∪ {q})
    (hqP : q ∈ P) (hd : Disjoint P Q) (h1 : csum P = dprod Q) (h2 : csum Q = dprod P) :
    ∃ A C : Finset Nat, Disjoint A C ∧ A ∪ C = S ∧ C.Nonempty ∧ localTests A C ∧
      csum C = q*dprod A ∧ dprod C = q*csum A + dprod A := by
  let A := P.erase q
  have hPA : P = A ∪ {q} := by simp [A,hqP]
  have hqA : q ∉ A := Finset.notMem_erase q P
  have hAQ : Disjoint A Q := hd.mono_left (Finset.erase_subset q P)
  have hQA : q ∉ Q := fun h => Finset.disjoint_left.mp hd hqP h
  have hUS : A ∪ Q = S := by
    ext r
    by_cases he : r=q
    · subst r; simp [hqA,hQA,hqS]
    · have hh : r ∈ P ∪ Q ↔ r ∈ S ∪ {q} := hu ▸ Iff.rfl
      simpa [A,he] using hh
  have hA : ∀ p ∈ A, p.Prime := fun p h => hp p (Finset.mem_of_mem_erase h)
  have hb : csum Q = q*dprod A := by
    rw [h2,hPA,dprod_insert_prime hqA,Nat.mul_comm]
  have ha : dprod Q = q*csum A + dprod A := by
    rw [←h1,hPA,csum_insert_prime hqA hq.pos]
  have hc : Q.Nonempty := by
    by_contra he
    have := Finset.not_nonempty_iff_eq_empty.mp he
    rw [this] at hb
    have hpv : 0 < q*dprod A := Nat.mul_pos hq.pos (dprod_pos hA)
    have hzero : 0 = q*dprod A := by simpa [csum] using hb
    omega
  refine ⟨A,Q,hAQ,hUS,hc,(all_tests_iff_dvd hA ht).mpr ?_,hb,ha⟩
  have he : dprod A ^ 2 + csum A * csum Q = dprod (A ∪ Q) := by
    rw [dprod_union_disjoint hAQ,ha,hb]; ring
  rw [he]

/-- Every positive answer on a fixed base and any fresh prime tail supplies a
nonempty opposite-side partition satisfying all local congruences. -/
theorem crossed_partition_of_solution {S P Q : Finset Nat} {q : Nat} (hq : q.Prime) (hqS : q ∉ S)
    (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime) (hu : P ∪ Q = S ∪ {q})
    (he : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) = 1) :
    ∃ A C : Finset Nat, Disjoint A C ∧ A ∪ C = S ∧ C.Nonempty ∧ localTests A C ∧
      csum C = q*dprod A ∧ dprod C = q*csum A + dprod A := by
  rw [recipSum_eq P hp,recipSum_eq Q ht] at he
  obtain ⟨h1,h2⟩ := solution_structure (rigidity_coprime P hp) (rigidity_coprime Q ht)
    (dprod_pos hp).ne' (dprod_pos ht).ne' he
  have hd := solution_disjoint hp ht h2
  have hqU : q ∈ P ∪ Q := hu ▸ Finset.mem_union_right _ (Finset.mem_singleton_self q)
  rcases Finset.mem_union.mp hqU with h | h
  · exact ordered_partition hq hqS hp ht hu h hd h1 h2
  · exact ordered_partition hq hqS ht hp (by rwa [Finset.union_comm]) h hd.symm h2 h1

theorem partition_of_solution {S P Q : Finset Nat} {q : Nat} (hq : q.Prime) (hqS : q ∉ S)
    (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime) (hu : P ∪ Q = S ∪ {q})
    (he : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) = 1) :
    ∃ A C : Finset Nat, Disjoint A C ∧ A ∪ C = S ∧ C.Nonempty ∧ localTests A C := by
  obtain ⟨A,C,hd,hs,hc,hh,_,_⟩ := crossed_partition_of_solution hq hqS hp ht hu he
  exact ⟨A,C,hd,hs,hc,hh⟩
theorem excludes_of_no_local_partition {S P Q : Finset Nat} {q : Nat}
    (h : ∀ A C : Finset Nat, Disjoint A C → A ∪ C = S → C.Nonempty → ¬localTests A C)
    (hq : q.Prime) (hqS : q ∉ S) (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = S ∪ {q}) : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 := by
  intro he
  obtain ⟨A,C,hd,hs,hc,hh⟩ := partition_of_solution hq hqS hp ht hu he
  exact h A C hd hs hc hh

#print axioms partition_of_solution
#print axioms excludes_of_no_local_partition
end TailCertificate.Local
