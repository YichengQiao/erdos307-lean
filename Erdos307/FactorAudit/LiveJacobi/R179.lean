import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R179
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨179,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 283, 367, 389],175498932391653930497497104849633459731084163063796403680710985044450347145317597368072649191009678952142562478970,702024088923485043529242413325748208483598717634871553186587005662542072837578918562266945156708337672803316278109,28359356869321539253993927214369559262065379685938463743065484740684256308529089976348392669621864233066362229,false,1021816889943888719262114961255015478016521⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R179
