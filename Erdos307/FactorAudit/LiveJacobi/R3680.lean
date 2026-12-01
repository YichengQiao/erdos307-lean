import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R3680
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨3680,[173, 179, 181, 191, 193, 199, 211, 223, 227, 229, 233, 239, 241, 257, 263, 269, 271, 277, 283, 311],156127927450594488524196404849998620560653167485725307356069626827116292879820993727609588028497692883125524733810,624517790760560377091114103810962506761189127900799542703364185633643135097771013388865986200018082919662819984337,6080958182422994328484410968024518576457957898313279085678325177963578487038478427634086027311387160721049097,false,77684411406649146592775787518170819813⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R3680
