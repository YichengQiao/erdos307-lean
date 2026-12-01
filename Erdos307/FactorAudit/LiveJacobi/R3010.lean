import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R3010
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨3010,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 277, 283, 311, 349],161394568844978581675006529706958963862309310600319367881758258367063358017798839359687147662549253649868016214330,645608966607694971361095389455036889358993565314155597508072580242015682443059098155673304891414605692613773397661,30691227780644661069270627201033909756322912878125981039546773762250371863740716924714241217591093141708540341,false,131708795581830565212402594323298925040173820401⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R3010
