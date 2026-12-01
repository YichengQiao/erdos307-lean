import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R1566
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨1566,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 269, 271, 277, 283, 311, 347],157901924702921818600487373158276334170313945290892223603047204809439757733598900892510302082230974357496970680690,631655638328901050045958462407860241089857520464732383758006090991748215908237485706280484227956070609515358139553,47939517213775644008969774754904408601739301163489345817271753989184973841882136239275899032173179527475416793,true,711496455570654149305173997609587505242137931539⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R1566
