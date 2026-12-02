import Mathlib.Tactic

namespace Erdos307.Paired

/-- Eliminate both unknown last factors. The statement does not divide by a
coefficient, so it also applies when either coefficient vanishes. -/
theorem regular {d e a b q m x z : ℤ}
    (hu : d*x+2=(q+2)*m) (hv : e*z=(q+2)*m+2)
    (ha : a*x+d=q*(m-1)) (hb : b*z+e=q*(m+1)) :
    (d*q+d^2-2*a)*(q*(e-b)-2*b) =
    (-e*q+e^2+2*b)*(q*(d-a)-2*a) := by
  have left : d*q+d^2-2*a=m*(q*(d-a)-2*a) := by
    linear_combination d*ha-a*hu
  have right : -e*q+e^2+2*b=m*(q*(e-b)-2*b) := by
    linear_combination e*hb-b*hv
  rw [left, right]
  ring

theorem biased {d e a b q m x z : ℤ}
    (hu : d*x+2=(q+2)*m) (hv : e*z=(q+2)*m+2)
    (ha : a*x+d=(2*q+2)*m-q-2) (hb : b*z+e=q-2-2*m) :
    (d*q+d^2+2*d-2*a)*(-b*q-2*(e+b)) =
    (-e*q+e^2+2*e+2*b)*(q*(2*d-a)+2*(d-a)) := by
  have left : d*q+d^2+2*d-2*a=m*(q*(2*d-a)+2*(d-a)) := by
    linear_combination d*ha-a*hu
  have right : -e*q+e^2+2*e+2*b=m*(-b*q-2*(e+b)) := by
    linear_combination e*hb-b*hv
  rw [left, right]
  ring

end Erdos307.Paired

#print axioms Erdos307.Paired.regular
#print axioms Erdos307.Paired.biased
