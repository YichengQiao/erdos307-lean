import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R2056
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨2056,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 257, 263, 269, 271, 283, 311, 373],171853681816096193826062825243536237958826121605503262726475908876722026410745336670288960527316071284583589480730,687421011943958507708390833461984262351151769578529052121673365954717040720524345265017740695157402385333536932701,6284679573732404139532487839310515847283156516001215769730447828935077542998583861898585893117246999179009781,false,58128809806849699381242703975910299778883408727⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R2056
