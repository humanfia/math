import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace Geometry.Equichordal

noncomputable def fanDirectionFunction (w : ℂ) : ℂ :=
  Complex.cpow (1 + w ^ 2) (-(1 : ℂ) / 2)

noncomputable def fanSlopeTransfer (b x : ℂ) : ℂ := (x - b) / (x + b)

noncomputable def fanTransverseFactor (b μ x : ℂ) : ℂ :=
  μ * fanSlopeTransfer b x

def semiProjectivePoint (b x w : ℂ) : ℂ × ℂ := (x, (x - b) * w)

noncomputable def fanPredecessor (b : ℂ) (s : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  let w := fanSlopeTransfer b q.1 * q.2
  (-q.1 + (if s then 1 else -1) * fanDirectionFunction w, w)

def fanPredecessorDomain (b : ℂ) : Set (ℂ × ℂ) :=
  {q | q.1 + b ≠ 0 ∧ ‖fanSlopeTransfer b q.1 * q.2‖ < 1}

noncomputable def fanPredecessorDerivative (b x : ℂ) :
    (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (-ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (fanSlopeTransfer b x • ContinuousLinearMap.snd ℂ ℂ ℂ)

end Geometry.Equichordal
