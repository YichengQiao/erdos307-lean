import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R341
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨341,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 271, 283, 307, 467],181604920657915027561175254114438326374527478228055825895241471919147988685405820293249696023518087991185477141870,726447380138316813975589424713827312679084019670749593816710452262949324552554593103757180672739603892923496737299,27697506656703730888408256074007180974106758526290235744564586357369810931311930758396578667251928181588169819,false,6416551815159614015032703256326455459905635903⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R341
