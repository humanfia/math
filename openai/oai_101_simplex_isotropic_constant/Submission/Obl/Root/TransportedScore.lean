import Submission.Obl.Root.LocalLipschitzWeakGradient
import Submission.Obl.Root.GaussianL2MapLimit

/-! The score composed with a Lipschitz transport has a bounded weak derivative. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ContDiff Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.TransportedScore

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

/-- Coordinate of the target score pulled back by the transport. -/
noncomputable def score (V : E → ℝ) (F : E → E) (k : Fin m) (x : E) : ℝ :=
  fderiv ℝ V (F x) (e k)

/-- The ordinary chain formula, interpreted almost everywhere. -/
noncomputable def scoreDerivative (V : E → ℝ) (F : E → E) (J : E → Mat)
    (r k : Fin m) (x : E) : ℝ :=
  fderiv ℝ (fderiv ℝ V) (F x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x) (e r)) (e k)

lemma score_lipschitz {V : E → ℝ} {F : E → E} {B K : NNReal}
    (hDV : LipschitzWith B (fderiv ℝ V)) (hF : LipschitzWith K F) (k : Fin m) :
    ∃ C : NNReal, LipschitzWith C (score V F k) := by
  exact ⟨_, (ContinuousLinearMap.apply ℝ ℝ (e k)).lipschitz.comp (hDV.comp hF)⟩

lemma score_derivative_ae {V : E → ℝ} {F : E → E} {J : E → Mat}
    (hV : ContDiff ℝ 2 V)
    (hJ : ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    (r k : Fin m) :
    (fun x => fderiv ℝ (score V F k) x (e r)) =ᵐ[γ] scoreDerivative V F J r k := by
  have hDV : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (show (1:WithTop ℕ∞)+1 ≤ 2 by norm_num)).differentiable one_ne_zero
  filter_upwards [hJ] with x hx
  have hh := (ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp x
    ((hDV (F x)).hasFDerivAt.comp x hx)
  exact congrArg (fun A : E →L[ℝ] ℝ => A (e r)) hh.fderiv

/-- The pulled-back score lies in Gaussian H1, with its derivative given by the
Hessian chain formula and essentially bounded in every coordinate. -/
theorem transported_score {V : E → ℝ} {F : E → E} {J : E → Mat} {B K : NNReal}
    (hV : ContDiff ℝ 2 V) (hDV : LipschitzWith B (fderiv ℝ V))
    (hF : LipschitzWith K F)
    (hJ : ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x) :
    (∀ k, MemLp (score V F k) 2 γ) ∧
    (∀ r k, MemLp (scoreDerivative V F J r k) ⊤ γ) ∧
    ∀ k, GaussianH1Duality.HasWeakGradient (score V F k) (fun r => scoreDerivative V F J r k) := by
  have hder (r k : Fin m) := score_derivative_ae hV hJ r k
  refine ⟨?_,?_,?_⟩
  · intro k
    obtain ⟨C,hC⟩ := score_lipschitz hDV hF k
    exact GaussianL2MapLimit.memLp_of_lipschitz hC
  · intro r k
    obtain ⟨C,hC⟩ := score_lipschitz hDV hF k
    have hh : MemLp (fun x => fderiv ℝ (score V F k) x (e r)) ⊤ γ := by
      apply MemLp.of_bound (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
        ((C:ℝ)*‖e r‖)
      exact Eventually.of_forall fun x =>
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_fderiv_le_of_lip' ℝ C.property
            (Eventually.of_forall fun y => hC.norm_sub_le y x)) (norm_nonneg _))
    exact (memLp_congr_ae (hder r k)).mp hh
  · intro k
    obtain ⟨C,hC⟩ := score_lipschitz hDV hF k
    have hh := hasWeakGradient_of_locallyLipschitz hC.locallyLipschitz
    intro r z hz hzc
    calc
      (∫ x, scoreDerivative V F J r k x*z x ∂γ) =
          ∫ x, fderiv ℝ (score V F k) x (e r)*z x ∂γ := by
        apply integral_congr_ae
        filter_upwards [hder r k] with x hx
        rw [hx]
      _ = _ := hh r z hz hzc

end Submission.Obl.Root.TransportedScore
