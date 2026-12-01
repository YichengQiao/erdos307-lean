import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R2184
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨2184,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 241, 251, 257, 263, 271, 293, 307, 347],153737296030984052251164226176053448004029363065037625720122529860397413287429549389604404121113634693247332316690,615009235950873317480463018572498013847150455392964256701389513855010203257703408561167264408995001574151143760833,60051826937108475806113868284221831033003132813753820899394413420550107985211002749647924540462801161814494073,false,490683198597594077749461591561575424142957⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R2184
