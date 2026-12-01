import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R3180
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨3180,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 257, 263, 269, 271, 283, 293, 331],151205223508956840973348012205945579814155571799194623519917134728990515915425200067179668120154676939188390675370,604874852133794289377661791791046263150031906226515611516553131553887107250552090509960554713451593814141291651909,53958097966925484269742967263943893409619029737117436884592637925043588851290241241882232832886057387728950429,false,57911845194349628016277574946909320126190556489⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R3180
