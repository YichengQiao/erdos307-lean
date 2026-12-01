import Erdos307.TailAudit.ExtendedFamilies
import Erdos307.FactorExtra.Audit

namespace TailCertificate.CombinedFamilies
open Erdos307
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def pools := ExtendedFamilies.pools ++ NewFactor.Extra.rows.map NewFactor.Row.pool
theorem count : pools.length = 1268 := by decide
private def merge : Nat → List Nat → List Nat → List Nat
  | 0,xs,ys => xs ++ ys
  | _+1,[],ys => ys
  | _+1,xs,[] => xs
  | n+1,a::as,b::bs => if a ≤ b then a::merge n as (b::bs) else b::merge n (a::as) bs

private theorem merge_perm (n : Nat) (xs ys : List Nat) : (merge n xs ys).Perm (xs++ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons a as =>
      cases ys with
      | nil => simp [merge]
      | cons b bs =>
        by_cases h : a ≤ b
        · simpa [merge,h] using (ih as (b::bs)).cons a
        · simp only [merge,if_neg h]
          exact ((ih (a::as) bs).cons b).trans List.perm_middle.symm

private def order : Nat → List Nat → List Nat
  | 0,l => l
  | n+1,l =>
    let k := l.length/2
    merge l.length (order n (l.take k)) (order n (l.drop k))

private theorem order_perm (n : Nat) (l : List Nat) : (order n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    apply (merge_perm _ _ _).trans
    simpa using (ih (l.take (l.length/2))).append (ih (l.drop (l.length/2)))

private theorem nodup_of_sorted (l : List Nat)
    (h : (order 11 l).IsChain (· < ·)) : l.Nodup :=
  (order_perm 11 l).nodup_iff.mp (List.isChain_iff_pairwise.mp h).nodup
theorem distinct : pools.Nodup := by
  apply List.Nodup.of_map NewFactor.code
  apply nodup_of_sorted
  decide +kernel
theorem pinned {V : List Nat} (hm : V ∈ pools) : V ∈ survivorPools := by
  rcases List.mem_append.mp hm with h | h
  · exact ExtendedFamilies.pinned h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact NewFactor.Extra.survivors hr
theorem no_solution {V : List Nat} (hm : V ∈ pools) {q : Nat} (hq : q.Prime)
    (hf : q ∉ (forced39++V).toFinset) {P Q : Finset Nat} (hp : ∀ p ∈ P,p.Prime)
    (ht : ∀ p ∈ Q,p.Prime) (hu : P ∪ Q = (forced39++V).toFinset ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 := by
  rcases List.mem_append.mp hm with h | h
  · exact ExtendedFamilies.no_solution h hq hf hp ht hu
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact NewFactor.Extra.excludes hr hq hf hp ht hu

#print axioms count
#print axioms distinct
#print axioms pinned
#print axioms no_solution
end TailCertificate.CombinedFamilies
