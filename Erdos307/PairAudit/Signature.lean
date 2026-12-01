import Erdos307.Computational.Euler
import Mathlib.Data.Nat.Bitwise

namespace PairBits.Dictionary
open Erdos307

def code (l : List Nat) (negative : Nat → Bool) : Nat :=
  l.foldr (fun p rest => Nat.bit (negative p) rest) 0

theorem xor_code (l : List Nat) (a b : Nat → Bool) :
    code l a ^^^ code l b = code l (fun p => bne (a p) (b p)) := by
  induction l with
  | nil => simp [code]
  | cons p ps ih => simpa only [code,List.foldr_cons,Nat.xor_bit] using congrArg (Nat.bit (bne (a p) (b p))) ih

theorem code_congr {l : List Nat} {a b : Nat → Bool} (h : ∀ p ∈ l, a p = b p) :
    code l a = code l b := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change Nat.bit (a p) (code ps a) = Nat.bit (b p) (code ps b)
    rw [h p (List.mem_cons_self ..), ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]

def negative (p x : Nat) := decide (eulerSym p (x%p) = -1)

theorem sign_product {p x y : Nat} (hp : p.Prime) (hne : p ≠ 2)
    (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) :
    negative p (x*y) = bne (negative p x) (negative p y) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hx' : (((x : Nat) : Int) : ZMod p) ≠ 0 := by simpa using (ZMod.natCast_eq_zero_iff x p).not.mpr hx
  have hy' : (((y : Nat) : Int) : ZMod p) ≠ 0 := by simpa using (ZMod.natCast_eq_zero_iff y p).not.mpr hy
  unfold negative
  rw [← legendreSym_eq_eulerSym hne (x*y), ← legendreSym_eq_eulerSym hne x, ← legendreSym_eq_eulerSym hne y,
    Nat.cast_mul, legendreSym.mul]
  rcases legendreSym.eq_one_or_neg_one p hx' with h | h <;>
    rcases legendreSym.eq_one_or_neg_one p hy' with k | k <;> simp [h,k]

/-- A tail which satisfies the character conditions has the XOR signature of
the core (with the tested prime omitted from its product) and the penultimate prime. -/
theorem signature_key {heads : List Nat} {core r m : Nat}
    (h : ∀ p ∈ heads, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ core/p ∧ ¬p ∣ r)
    (hc : ∀ p ∈ heads, eulerSym p (m%p) = eulerSym p (((core/p)*r)%p)) :
    code heads (fun p => negative p m) =
      code heads (fun p => negative p (core/p)) ^^^ code heads (fun p => negative p r) := by
  rw [xor_code]
  apply code_congr
  intro p hp
  obtain ⟨hprime,hne,hx,hy⟩ := h p hp
  have hs := sign_product hprime hne hx hy
  simpa only [negative, ← hc p hp] using hs

#print axioms signature_key
end PairBits.Dictionary
