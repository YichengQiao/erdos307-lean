import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R3219
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨3219,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 251, 257, 263, 269, 271, 283, 293, 331],157479299173228909063528427650175686860386093450613487566386725381645724044695955256689197917671468513428572861070,629947360207129023094203026241113618023285385648149376044018117964203355650453543414151824494932918073756116275699,30163514213386840089315640410870581741011845695425778471216437620459471669722387395032824247044020041824831419,false,111504228948480916076149636966182214327⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R3219
