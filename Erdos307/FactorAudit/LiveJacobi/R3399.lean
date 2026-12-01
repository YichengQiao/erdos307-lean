import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R3399
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨3399,[173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 233, 239, 241, 251, 263, 269, 281, 283, 307, 311],152074780114093204448104077177119388081751648788870156488507486920905361634549031231989669669637992852919156389130,608347589754476501426578788470896128789509383914830385414952952199334953208208915028968990136584569668994002103541,48469298103683634162479762418576462502788759349759460923004515713506670012790101010311458032598257317376547021,false,90481690045678902917070812823180913012745342383999⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R3399
