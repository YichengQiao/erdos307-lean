import Erdos307.PairAudit.LowBounds

namespace PairBits.High.Registry

structure Row where
  tag : Nat
  upper : Nat
  expected : Nat

def Span (P : Nat → Prop) (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → P i

theorem join {P : Nat → Prop} {l m h : Nat} (left : Span P l m) (right : Span P m h) :
    Span P l h := by
  intro i hl hh
  exact if hm : i < m then left i hl hm else right i (by omega) hh

theorem single {P : Nat → Prop} {i : Nat} (p : P i) : Span P i (i+1) := by
  intro j hl hh
  have : j=i := by omega
  simpa only [this] using p

end PairBits.High.Registry
