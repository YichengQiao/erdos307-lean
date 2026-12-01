import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R3413
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨3413,[173, 179, 181, 191, 193, 197, 199, 211, 223, 229, 233, 239, 241, 257, 263, 269, 271, 277, 281, 313],135401911832269922414155945423114053826535348320078646656874687865248570037976592699031890157119867989238235658710,541704379592510401929883279301535050193952289218651475987281856768404799273666805306353828872780778078498659968367,96732263430712273259497609078834887810895938336889359783105307410519121760434510226268244301306121545717333527,false,825307402959429142714612995997095783455288323223⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R3413
