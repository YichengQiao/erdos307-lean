import Erdos307.TailInversion.FullTable.Main
import Erdos307.TailAudit.Full3593

namespace Erdos307.TwoDomain.Residual3593
open Finset TailCertificate TailCertificate.GPU12Families.First3593
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def inversionIds : List Nat := [66, 179, 325, 341, 377, 423, 446, 506, 510, 511, 650, 658, 834, 849, 866, 893, 899, 1062, 1148, 1151, 1186, 1200, 1235, 1278, 1309, 1312, 1375, 1397, 1449, 1480, 1566, 1723, 1824, 1867, 1913, 1959, 1966, 1967, 2056, 2153, 2184, 2200, 2579, 2600, 2617, 2623, 2646, 2661, 2701, 2797, 2905, 3010, 3028, 3031, 3153, 3180, 3219, 3232, 3271, 3273, 3399, 3413, 3504, 3579, 3627, 3664, 3680]
def unknown := Table.unknown.filter (fun r => inversionIds.contains r.id)
def grids : List (List Nat) := [
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 281, 307, 419],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 269, 311, 331, 359],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 277, 283, 311, 419],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 277, 293, 317, 421],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 283, 293, 311, 431],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 271, 277, 283, 463],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 271, 277, 359, 389],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 271, 313, 331, 367],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 277, 307, 311, 353],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 269, 271, 283, 317, 419],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 271, 283, 293, 331, 359],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 277, 281, 283, 347, 359],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 257, 271, 277, 293, 313, 389],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 263, 277, 281, 283, 311, 359],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 263, 269, 271, 281, 283, 409],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 269, 271, 277, 283, 307, 367],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 269, 271, 277, 307, 311, 331],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 397],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 251, 263, 269, 271, 281, 283, 443],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 251, 263, 277, 281, 283, 307, 347],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 251, 257, 263, 269, 281, 293, 313, 317],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 251, 257, 263, 269, 271, 293, 439],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 251, 263, 269, 271, 277, 281, 439],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 251, 263, 269, 271, 277, 311, 367],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 251, 263, 269, 271, 293, 311, 331],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 257, 263, 269, 277, 283, 307, 331],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 257, 263, 269, 281, 283, 307, 347],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 239, 241, 257, 269, 277, 281, 293, 307, 313],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 241, 251, 257, 263, 269, 271, 281, 311, 331],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 269, 271, 281, 307, 367],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 271, 277, 283, 311, 349],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 263, 269, 271, 277, 283, 383],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 257, 263, 269, 271, 283, 311, 317],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 239, 241, 251, 257, 263, 269, 271, 277, 283, 359],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 233, 239, 241, 251, 257, 263, 277, 283, 311, 367],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 233, 239, 241, 251, 257, 269, 281, 293, 307, 337],
[173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 233, 239, 251, 263, 269, 271, 277, 281, 283, 311],
[173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 257, 269, 271, 281, 317, 337]]
def tails := unknown.map Row.pool ++ grids
theorem sizes : grids.length=38 ∧ unknown.length=67 := by decide +kernel
theorem prepared {r : Row} (h : r∈unknown) : ready r Table.inv=true :=
  Table.prepared (List.mem_filter.mp h).1

private def pick (xs : List (List Nat)) : List Nat → List (List Nat)
  | [] => []
  | j::js => match xs.drop j with
    | [] => []
    | y::ys => y :: pick ys js
private theorem pick_mem {v : List Nat} (js : List Nat) (xs : List (List Nat)) (h : v∈pick xs js) : v∈xs := by
  induction js generalizing xs with
  | nil => simp [pick] at h
  | cons j js ih =>
    unfold pick at h
    split at h
    · contradiction
    next y ys e =>
      have selected : v∈xs.drop j := by
        rw [e]
        rcases List.mem_cons.mp h with eq|tail
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons.mpr (Or.inr (ih ys tail))
      exact List.mem_of_mem_drop selected
private theorem upin : unknown.map Row.pool = pick survivorPools [65, 112, 145, 15, 35, 45, 22, 59, 3, 0, 138, 7, 175, 14, 16, 26, 5, 162, 85, 2, 34, 13, 34, 42, 30, 2, 62, 21, 51, 30, 85, 156, 100, 42, 45, 45, 6, 0, 88, 96, 30, 15, 378, 20, 16, 5, 22, 14, 39, 95, 107, 104, 17, 2, 121, 26, 38, 12, 38, 1, 125, 13, 90, 74, 47, 36, 15] := by decide +kernel
private theorem dpin : grids = pick survivorPools [141, 154, 109, 7, 23, 168, 34, 126, 46, 127, 146, 11, 284, 162, 361, 105, 3, 103, 158, 54, 86, 41, 210, 13, 27, 84, 0, 13, 58, 145, 34, 18, 99, 74, 77, 34, 77, 70] := by decide +kernel

private theorem pin {v : List Nat} (h : v∈tails) : v∈survivorPools := by
  rcases List.mem_append.mp h with hu|hd
  · rw [upin] at hu
    exact pick_mem _ _ hu
  · rw [dpin] at hd
    exact pick_mem _ _ hd

private theorem distinct_all : (tails++bases).Nodup := by
  apply LiveFamilies.unique_of_sorted
  decide +kernel

theorem exact_complement : tails.toFinset=remaining := by
  obtain ⟨ht,_,dis⟩ := List.nodup_append'.mp distinct_all
  have contained : tails.toFinset ⊆ remaining := by
    intro v member
    have hv := List.mem_toFinset.mp member
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (pin hv), fun h =>
      (List.disjoint_left.mp dis) hv (List.mem_toFinset.mp h)⟩
  apply Finset.eq_of_subset_of_card_le contained
  rw [remaining_count,List.toFinset_card_of_nodup ht]
  decide

theorem sixtyone_of_checks
    (roots : ∀ v∈grids, CertifiedKill.excludesFamily v)
    (low : ∀ r∈unknown, Lower r) (high : ∀ r∈unknown, Upper r Table.inv)
    {P Q : Finset Nat} (hp : ∀ p∈P,p.Prime) (hq : ∀ q∈Q,q.Prime)
    (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ q∈Q,(q:ℚ)⁻¹)=1) : 61≤(P∪Q).card := by
  apply sixtyone_of_single_remaining _ hp hq eqn
  intro v hv
  rw [←exact_complement] at hv
  rcases List.mem_append.mp (List.mem_toFinset.mp hv) with h|h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    intro q qp fresh P Q hp' hq' shape
    exact excludes (prepared hr) (low r hr) (high r hr) qp fresh hp' hq' shape
  · exact roots _ h


/-- Already proved whole rows can also discharge either kind of obligation. -/
theorem sixtyone_with_closed (done : List (List Nat))
    (closed : ∀ v∈done, CertifiedKill.excludesFamily v)
    (roots : ∀ v∈grids, v∉done → CertifiedKill.excludesFamily v)
    (low : ∀ r∈unknown, r.pool∉done → Lower r)
    (high : ∀ r∈unknown, r.pool∉done → Upper r Table.inv)
    {P Q : Finset Nat} (hp : ∀ p∈P,p.Prime) (hq : ∀ p∈Q,p.Prime)
    (eqn : (∑ p∈P,(p:ℚ)⁻¹)*(∑ p∈Q,(p:ℚ)⁻¹)=1) : 61≤(P∪Q).card := by
  apply sixtyone_of_single_remaining _ hp hq eqn
  intro v hv q qp fresh P Q hp' hq' shape
  by_cases proved : v∈done
  · exact closed v proved qp fresh hp' hq' shape
  rw [←exact_complement] at hv
  rcases List.mem_append.mp (List.mem_toFinset.mp hv) with h|h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact excludes (prepared hr) (low r hr proved) (high r hr proved) qp fresh hp' hq' shape
  · exact roots _ h proved qp fresh hp' hq' shape

#print axioms sizes
#print axioms prepared
#print axioms exact_complement
#print axioms sixtyone_of_checks
#print axioms sixtyone_with_closed
end Erdos307.TwoDomain.Residual3593
