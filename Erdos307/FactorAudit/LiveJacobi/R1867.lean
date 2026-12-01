import Erdos307.FactorAudit.CheckedJacobiFamily

namespace NewFactor.LiveJacobi.R1867
open Erdos307 TailCertificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

def r : NewFactor.Row := ⟨1867,[173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 257, 271, 281, 283, 293, 383],165740264404869238423313348480559549304060298378016731860175067770597061251856681143451664487263577812847407150170,662992073452434002887211476991900677033379405667397307720574013524275187124414357309379244663892583199322954784269,31015832957049193958083069662479817138212155330380279873742441886942116987632735572586714838271947933326183589,false,140113923846914579777022353861290990439⟩

theorem excludes {q : Nat} (hq : q.Prime) (hf : q ∉ r.base)
    {P Q : Finset Nat} (hp : ∀ p ∈ P, p.Prime) (ht : ∀ p ∈ Q, p.Prime)
    (hu : P ∪ Q = r.base ∪ {q}) :
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ p ∈ Q, (p : ℚ)⁻¹) ≠ 1 :=
  NewFactor.excludes_checked (r:=r) (by decide) (by decide) hq hf hp ht hu

theorem member : r.pool ∈ Erdos307.survivorPools :=
  NewFactor.pinned_of_check (r:=r) (by decide)

#print axioms excludes
#print axioms member
end NewFactor.LiveJacobi.R1867
