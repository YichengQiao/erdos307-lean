import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.GPU13Row2905
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨2905,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 281, 439],170580469910674780507903687352223051289703598287390254445203955768920005770402049298242877602721979322079160498970,682357676655258855783109602695574892917368207884345476257346917155096479587892640665421176410146024790798322314749,35797012559733751494853286682687758553814734784458476531094079416456506284443472449665999258107502481680318869,true,28846841088030124688920417671239849029⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.GPU13Row2905
