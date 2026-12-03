import Submission.Obl.Root.ExponentialInterpolation
import Submission.Obl.Entropy__mollified_convex_sequence.Hessian

open MeasureTheory Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.HomotopyPotential

open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

noncomputable def potential (V : E → ℝ) (θ : ℝ) (x : E) : ℝ :=
  (1 - θ) * (‖x‖ ^ 2 / 2) + θ * V x

noncomputable def normalizedPotential (V : E → ℝ) (θ : ℝ) (x : E) : ℝ :=
  potential V θ x + Real.log (∫ y, Real.exp (-potential V θ y))

theorem hessian_potential {V : E → ℝ} (hV : ContDiff ℝ 2 V) (θ : ℝ) (x v : E) :
    fderiv ℝ (fderiv ℝ (potential V θ)) x v v =
      (1 - θ) * ‖v‖ ^ 2 + θ * fderiv ℝ (fderiv ℝ V) x v v := by
  have hd := hV.differentiable (by norm_num)
  have hd2 := (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he : fderiv ℝ (fun y => θ * V y) = fun y => θ • fderiv ℝ V y :=
    funext fun y => ((hd y).hasFDerivAt.const_mul θ).fderiv
  have hscale : fderiv ℝ (fderiv ℝ (fun y => θ * V y)) x v v =
      θ * fderiv ℝ (fderiv ℝ V) x v v := by
    rw [he]
    have hder := ((hd2 x).hasFDerivAt.const_smul θ).fderiv
    convert! congrArg (fun L : E →L[ℝ] (E →L[ℝ] ℝ) => L v v) hder using 1
  have hp : potential V θ = fun y => θ * V y + ((1 - θ) / 2) * ‖y‖ ^ 2 := by
    ext y
    dsimp [potential]
    ring
  rw [hp, Submission.Obl.Entropy__mollified_convex_sequence.add_quadratic_hessian
    (contDiff_const.mul hV), hscale]
  ring

/-- The Hessian constants can be chosen uniformly along the Gaussian interpolation. -/
theorem uniform_hessian_bounds {V : E → ℝ} (hV : SmoothPotential V) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (potential V θ)) x v v ∧
      fderiv ℝ (fderiv ℝ (potential V θ)) x v v ≤ b * ‖v‖ ^ 2 := by
  obtain ⟨hVc, c, C, hc, hcC, hbounds⟩ := hV
  refine ⟨min 1 c, max 1 C, lt_min (by norm_num) hc,
    (min_le_left 1 c).trans (le_max_left 1 C), ?_⟩
  intro θ hθ x v
  rw [hessian_potential (hVc.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))]
  have hlo := mul_le_mul_of_nonneg_left (hbounds x v).1 hθ.1
  have hhi := mul_le_mul_of_nonneg_left (hbounds x v).2 hθ.1
  have hmin1 := mul_le_mul_of_nonneg_right (min_le_left 1 c) (sq_nonneg ‖v‖)
  have hminc := mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg ‖v‖)
  have hmax1 := mul_le_mul_of_nonneg_right (le_max_left 1 C) (sq_nonneg ‖v‖)
  have hmaxC := mul_le_mul_of_nonneg_right (le_max_right 1 C) (sq_nonneg ‖v‖)
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hmin1),
      mul_le_mul_of_nonneg_left hminc hθ.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hmax1),
      mul_le_mul_of_nonneg_left hmaxC hθ.1]

/-- The normalizing constant leaves the Hessian of the interpolation unchanged. -/
theorem hessian_normalizedPotential (V : E → ℝ) (θ : ℝ) (x v : E) :
    fderiv ℝ (fderiv ℝ (normalizedPotential V θ)) x v v =
      fderiv ℝ (fderiv ℝ (potential V θ)) x v v := by
  have he : fderiv ℝ (normalizedPotential V θ) = fderiv ℝ (potential V θ) :=
    funext fun y => fderiv_add_const _
  rw [he]

/-- The normalized interpolation has the same uniform Hessian interval. -/
theorem uniform_normalized_hessian_bounds {V : E → ℝ} (hV : SmoothPotential V) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x v : E,
      a * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (normalizedPotential V θ)) x v v ∧
      fderiv ℝ (fderiv ℝ (normalizedPotential V θ)) x v v ≤ b * ‖v‖ ^ 2 := by
  obtain ⟨a, b, ha, hab, hb⟩ := uniform_hessian_bounds hV
  refine ⟨a, b, ha, hab, ?_⟩
  intro θ hθ x v
  rw [hessian_normalizedPotential]
  exact hb θ hθ x v

theorem smoothPotential_potential {V : E → ℝ} (hV : SmoothPotential V)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : SmoothPotential (potential V θ) := by
  obtain ⟨a, b, ha, hab, hb⟩ := uniform_hessian_bounds hV
  refine ⟨?_, a, b, ha, hab, hb θ hθ⟩
  unfold potential
  have hquad : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x : E => ‖x‖ ^ 2 / 2) := by
    exact (contDiff_norm_sq ℝ).div_const 2
  exact (contDiff_const.mul hquad).add (contDiff_const.mul hV.1)

theorem smoothPotential_normalizedPotential {V : E → ℝ} (hV : SmoothPotential V)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : SmoothPotential (normalizedPotential V θ) :=
  (smoothPotential_potential hV hθ).add_const _

/-- Normalized potentials are jointly continuous in parameter and position. -/
theorem continuousOn_normalizedPotential {V : E → ℝ} (hVc : Continuous V)
    (hV : Integrable (fun x => Real.exp (-V x)) volume) :
    ContinuousOn (fun p : ℝ × E => normalizedPotential V p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨hc, hp⟩ := ExponentialInterpolation.interpolated_mass_continuous_and_pos
    (by fun_prop) hVc (ExponentialInterpolation.gaussian_endpoint_moments m).1 hV
  have hlog := hc.log (fun θ hθ => (hp θ hθ).ne')
  have hbase : Continuous (fun p : ℝ × E => potential V p.1 p.2) := by
    unfold potential
    fun_prop
  exact hbase.continuousOn.add (hlog.comp continuousOn_fst (fun _ hp => hp.1))

/-- The potential convergence needed by the transport equation is locally uniform. -/
theorem tendstoLocallyUniformly_normalizedPotential {V : E → ℝ} (hVc : Continuous V)
    (hV : Integrable (fun x => Real.exp (-V x)) volume)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    TendstoLocallyUniformly (normalizedPotential V) (normalizedPotential V θ)
      (𝓝[Icc (0 : ℝ) 1] θ) := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have hcont : Continuous (normalizedPotential V θ) := by
    unfold normalizedPotential potential
    fun_prop
  have hleft : Tendsto (fun p : ℝ × E => normalizedPotential V θ p.2)
      (𝓝[Icc (0 : ℝ) 1] θ ×ˢ 𝓝 x) (𝓝 (normalizedPotential V θ x)) :=
    hcont.continuousAt.tendsto.comp tendsto_snd
  have hright : Tendsto (fun p : ℝ × E => normalizedPotential V p.1 p.2)
      (𝓝[Icc (0 : ℝ) 1] θ ×ˢ 𝓝 x) (𝓝 (normalizedPotential V θ x)) := by
    have h := continuousOn_normalizedPotential hVc hV (θ, x) ⟨hθ, mem_univ _⟩
    simpa only [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ] using h
  exact (hleft.prodMk_nhds hright).mono_right (nhds_le_uniformity _)

end Submission.Obl.Root.HomotopyPotential
