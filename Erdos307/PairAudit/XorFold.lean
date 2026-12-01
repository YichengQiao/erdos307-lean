import Erdos307.PairAudit.Signature
import Erdos307.PairNecessary
import Erdos307.Level60Sectors

namespace PairBits.Dictionary
open Erdos307

/-- Each prime contributes its character vector. At its own coordinate its
contribution is a zero bit, corresponding to omitting this prime as a factor. -/
def combined (hs xs : List Nat) :=
  xs.foldr (fun x rest => code hs (fun p => negative p x) ^^^ rest) 0

def omitProduct (p : Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => if x = p then omitProduct p xs else x * omitProduct p xs

private theorem prime_not_dvd {p x : Nat} (hp : p.Prime) (hx : x.Prime) (h : x ≠ p) :
    ¬p ∣ x := by
  intro hd
  rcases (Nat.dvd_prime hx).mp hd with h1 | h1
  · exact hp.ne_one h1
  · exact h h1.symm

private theorem omit_unit {p : Nat} (hp : p.Prime) (xs : List Nat)
    (hxs : ∀ x ∈ xs, x.Prime) : ¬p ∣ omitProduct p xs := by
  induction xs with
  | nil => simpa [omitProduct] using hp.not_dvd_one
  | cons x xs ih =>
    have htail := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    by_cases h : x = p
    · simpa [omitProduct,h] using htail
    · rw [omitProduct,if_neg h]
      intro hd
      exact (hp.dvd_mul.mp hd).elim (prime_not_dvd hp (hxs x (List.mem_cons_self ..)) h) htail

private theorem neg_self {p : Nat} (hp : p.Prime) : negative p p = false := by
  have hp' := hp.two_le
  have h : p/2 ≠ 0 := by omega
  simp [negative,eulerSym,h]

private theorem neg_one {p : Nat} (hp : p.Prime) : negative p 1 = false := by
  simp [negative,eulerSym,Nat.mod_eq_of_lt hp.one_lt]

private theorem code_false (hs : List Nat) : code hs (fun _ => false) = 0 := by
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    change Nat.bit false (code hs (fun _ => false)) = 0
    rw [ih]
    rfl

theorem combined_eq (hs xs : List Nat) (hh : ∀ p ∈ hs, p.Prime ∧ p ≠ 2)
    (hxs : ∀ x ∈ xs, x.Prime) :
    combined hs xs = code hs (fun p => negative p (omitProduct p xs)) := by
  induction xs with
  | nil =>
    change 0 = code hs (fun p => negative p 1)
    rw [← code_false hs]
    exact code_congr (fun p hp => (neg_one (hh p hp).1).symm)
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, y.Prime := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    change code hs (fun p => negative p x) ^^^ combined hs xs = _
    rw [ih ht,xor_code]
    apply code_congr
    intro p hp
    obtain ⟨hp',hne⟩ := hh p hp
    by_cases h : x = p
    · subst x
      simp [omitProduct,neg_self hp']
    · rw [omitProduct,if_neg h]
      exact (sign_product hp' hne (prime_not_dvd hp' (hxs x (List.mem_cons_self ..)) h)
        (omit_unit hp' xs ht)).symm

private theorem omit_filter (xs : List Nat) (p : Nat) :
    omitProduct p xs = (xs.filter fun x => decide (x ≠ p)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x=p <;> simp [omitProduct,h,ih]

theorem combined_finset {hs xs : List Nat} (hh : ∀ p ∈ hs, p.Prime ∧ p ≠ 2)
    (hxs : ∀ x ∈ xs, x.Prime) (hd : xs.Nodup) :
    combined hs xs = code hs (fun p => negative p (dprod (xs.toFinset.erase p))) := by
  rw [combined_eq hs xs hh hxs]
  apply code_congr
  intro p _
  apply congrArg (negative p)
  rw [omit_filter]
  let ys := xs.filter fun x => decide (x ≠ p)
  have he : xs.toFinset.erase p = ys.toFinset := by
    ext x
    simp [ys,and_comm]
  have hy : ys.Nodup := hd.filter _
  rw [he,dprod,List.prod_toFinset _ hy]
  simp [ys]

theorem cycle_code {U : Finset Nat} (hU : ∀ p ∈ U, p.Prime) (hh : IsCycle U)
    {m : Nat} (hm : m ∈ U) {hs : List Nat}
    (heads : ∀ p ∈ hs, p ∈ U.erase m ∧ p ≠ 2) :
    code hs (fun p => negative p m) =
      code hs (fun p => negative p (dprod ((U.erase m).erase p))) := by
  obtain ⟨P,Q,hd,hunion,hp,hq⟩ := hh
  have hR : ∀ p ∈ U.erase m,p.Prime := fun p h => hU p (Finset.mem_of_mem_erase h)
  have he : P ∪ Q = U.erase m ∪ {m} := by simpa [hm] using hunion
  obtain ⟨_,hchar⟩ := pair_necessary hR (hU m hm) (Finset.notMem_erase m U) hd he hp hq
  apply code_congr
  intro p h
  obtain ⟨hmem,hne⟩ := heads p h
  haveI : Fact p.Prime := ⟨hR p hmem⟩
  have hs' := hchar p hmem hne
  simp only [legendreSym_eq_eulerSym hne] at hs'
  simp only [negative,hs']

/-- In any actual cycle the core's bitwise signature exactly equals the
joint signature of the two removed primes. No bound on either prime is used. -/
theorem cycle_core_xor {U : Finset Nat} (hU : ∀ p ∈ U, p.Prime) (hh : IsCycle U)
    {m r : Nat} (hm : m ∈ U) {core hs : List Nat} (hd : (r::core).Nodup)
    (hbase : (r::core).toFinset = U.erase m)
    (heads : ∀ p ∈ hs, p ∈ U.erase m ∧ p ≠ 2) :
    combined hs core = code hs (fun p => negative p r) ^^^ code hs (fun p => negative p m) := by
  have hp : ∀ p ∈ hs,p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨hU p (Finset.mem_of_mem_erase (heads p h).1),(heads p h).2⟩
  have hc : ∀ p ∈ r::core,p.Prime := by
    intro p h
    have h' := List.mem_toFinset.mpr h
    rw [hbase] at h'
    exact hU p (Finset.mem_of_mem_erase h')
  have h := cycle_code hU hh hm heads
  rw [← hbase, ← combined_finset hp hc hd] at h
  change code hs (fun p => negative p m) = code hs (fun p => negative p r) ^^^ combined hs core at h
  rw [h, ← Nat.xor_assoc]
  simp

#print axioms combined_finset
#print axioms cycle_core_xor
end PairBits.Dictionary
