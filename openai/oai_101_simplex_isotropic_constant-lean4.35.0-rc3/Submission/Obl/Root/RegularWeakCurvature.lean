import Submission.Obl.Entropy__transport_integrated_multiplier.Hessian
import Submission.Obl.Entropy__smooth_approximation.Normalization

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff Matrix.Norms.L2Operator

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__transport_integrated_multiplier

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

/-- The target-curvature term in the weak equation is positive semidefinite
and essentially bounded under the regular-target Hessian bounds. -/
theorem regular_transport_curvature {V : E → ℝ} (hV : Regular V)
    {F : E → E} (hF : Continuous F) {J : E → Mat}
    (hJ : EntryLp ⊤ J γ) (hsym : ∀ᵐ x ∂γ, (J x).IsHermitian) :
    EntryLp ⊤ (fun x => J x*Matrix.of (fun u v => fderiv ℝ (fderiv ℝ V) (F x) (e u) (e v))*J x) γ ∧
    ∀ᵐ x ∂γ, (J x*Matrix.of (fun u v => fderiv ℝ (fderiv ℝ V) (F x) (e u) (e v))*J x).PosSemidef := by
  obtain ⟨c,C,hc,hcC,hbounds⟩ := hV.1.2
  have hlo (x v : E) : 0≤fderiv ℝ (fderiv ℝ V) x v v :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hbounds x v).1
  have hB := entryLp_top_hessian_comp (μ := γ) hV.1.1 hF (hc.le.trans hcC)
    (fun x v => ⟨hlo x v,(hbounds x v).2⟩)
  refine ⟨(hJ.mul (r := ⊤) hB).mul hJ,?_⟩
  filter_upwards [hsym] with x hx
  have hh := (hessian_matrix_posSemidef hV.1.1 hlo (F x)).mul_mul_conjTranspose_same (J x)
  simpa only [hx.eq] using hh

end Submission.Obl.Root
