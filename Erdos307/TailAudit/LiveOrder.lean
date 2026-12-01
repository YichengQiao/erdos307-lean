import Mathlib.Data.List.Sort
namespace TailCertificate.LiveOrder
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

def order : Nat → List Nat → List Nat
  | 0,l => l
  | n+1,l =>
    let k := l.length/2
    merge l.length (order n (l.take k)) (order n (l.drop k))

theorem order_perm (n : Nat) (l : List Nat) : (order n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    apply (merge_perm _ _ _).trans
    simpa using (ih (l.take (l.length/2))).append (ih (l.drop (l.length/2)))

end TailCertificate.LiveOrder
