import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ShortChart
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ChartTurning
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ShortLoops

open Set Filter Metric Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ,ℝ × ℝ) I (ℝ × ℝ) M ∞)

lemma contDiffAt_curve_coordinates {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ t) (ht : γ t ∈ φ.target) :
    ContDiffAt ℝ ∞ (φ.symm ∘ γ) t :=
  ((φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds ht)).comp t hγ).contDiffAt

set_option backward.isDefEq.respectTransparency false in
lemma partialChart_curve_velocity_at {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ t) (ht : γ t ∈ φ.target) :
    mfderiv 𝓘(ℝ,ℝ × ℝ) I φ (φ.symm (γ t)) (deriv (φ.symm ∘ γ) t) =
      mfderiv 𝓘(ℝ) I γ t 1 := by
  let c : ℝ → ℝ × ℝ := φ.symm ∘ γ
  have hc := contDiffAt_curve_coordinates φ hγ ht
  have hd := (hc.differentiableAt (by simp)).hasDerivAt
  have hp := (φ.isLocalDiffeomorphAt _ _ _ (φ.map_target ht)).mdifferentiableAt (by simp)
  have hm := hd.differentiableAt.mdifferentiableAt
  have he : (φ ∘ c : ℝ → M) =ᶠ[𝓝 t] γ := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds ht)] with s hs
    exact φ.right_inv hs
  have h := congrArg (fun L => L 1) (mfderiv_comp t hp hm)
  rw [he.mfderiv_eq] at h
  erw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
  dsimp [NormedSpace.fromTangentSpace, tangentSpaceCastModel, tangentSpaceCast] at h
  change mfderiv 𝓘(ℝ) I γ t 1 =
    mfderiv 𝓘(ℝ,ℝ × ℝ) I φ (φ.symm (γ t)) ((1 : ℝ) • deriv (φ.symm ∘ γ) t) at h
  simpa only [one_smul] using h.symm

lemma planeComplex_deriv {c : ℝ → ℝ × ℝ} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    deriv (planeComplex ∘ c) t = planeComplex (deriv c t) :=
  (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv

lemma curve_coordinates_speed_sq {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ t) (ht : γ t ∈ φ.target) :
    diskGram (RiemannianBundle.g (E := TangentSpace I)) φ (φ.symm (γ t))
      (deriv (φ.symm ∘ γ) t) (deriv (φ.symm ∘ γ) t) =
      ‖mfderiv 𝓘(ℝ) I γ t 1‖ ^ 2 := by
  unfold diskGram
  erw [partialChart_curve_velocity_at φ hγ ht]
  erw [φ.right_inv ht]
  change inner ℝ (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) = _
  exact real_inner_self_eq_norm_sq _

lemma curve_coordinates_speed_le {R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hsmall : C * R ^ 2 ≤ 1/2)
    (hmetric : ∀ z ∈ closedBall 0 R, ∀ a b,
      |diskGram (RiemannianBundle.g (E := TangentSpace I)) φ z a b - (a.1*b.1+a.2*b.2)| ≤
        C * ‖z‖ ^ 2 * ‖a‖ * ‖b‖)
    {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ t)
    (ht : γ t ∈ φ.target) (hsize : ‖φ.symm (γ t)‖ ≤ R) :
    ‖deriv (fun s => planeComplex (φ.symm (γ s))) t‖ ≤ 2 * ‖mfderiv 𝓘(ℝ) I γ t 1‖ := by
  have hc := contDiffAt_curve_coordinates φ hγ ht
  rw [show (fun s => planeComplex (φ.symm (γ s))) = planeComplex ∘ (φ.symm ∘ γ) from rfl,
    planeComplex_deriv (hc.differentiableAt (by simp))]
  let B := diskGram (RiemannianBundle.g (E := TangentSpace I)) φ (φ.symm (γ t))
  have hdiag (w : ℝ × ℝ) : |B w w - (w.1*w.1+w.2*w.2)| ≤ (C*R^2)*‖w‖*‖w‖ := by
    apply (hmetric _ (mem_closedBall_zero_iff.mpr hsize) w w).trans
    gcongr
  have hn (w : ℝ × ℝ) : 0 ≤ B w w := by
    change 0 ≤ inner ℝ (mfderiv 𝓘(ℝ,ℝ × ℝ) I φ (φ.symm (γ t)) w)
      (mfderiv 𝓘(ℝ,ℝ × ℝ) I φ (φ.symm (γ t)) w)
    exact real_inner_self_nonneg
  have h := diagonal_norm_bound (by positivity : 0 ≤ C*R^2) hsmall hdiag hn (deriv (φ.symm ∘ γ) t)
  change _ ≤ 2 * Real.sqrt (diskGram (RiemannianBundle.g (E := TangentSpace I)) φ (φ.symm (γ t)) _ _) at h
  rw [curve_coordinates_speed_sq φ hγ ht, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
