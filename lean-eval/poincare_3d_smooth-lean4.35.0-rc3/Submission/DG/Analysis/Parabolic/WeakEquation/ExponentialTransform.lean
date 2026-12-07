-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/LocallyLipschitzExponentialProduct.lean, DifferentialGeometry/Analysis/Integration/Integral/WeightedTimeDerivative.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquation/ExponentialTransform.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/LocallyLipschitzExponentialProduct.lean ======
section



noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem mul_exp_neg_mul_nonneg_of_tsupport_subset
    {X : Type*} [TopologicalSpace X] {Ω : Set X} {a ell φ : X → ℝ}
    (ha : ∀ x ∈ Ω, 0 ≤ a x) (hφ : ∀ x, 0 ≤ φ x)
    (hsupp : tsupport φ ⊆ Ω) (x : X) :
    0 ≤ a x * Real.exp (-ell x) * φ x := by
  by_cases hx : x ∈ tsupport φ
  · exact mul_nonneg (mul_nonneg (ha x (hsupp hx)) (Real.exp_pos _).le) (hφ x)
  · have hzero : φ x = 0 := by
      by_contra hne
      exact hx (subset_tsupport φ hne)
    simp only [hzero, mul_zero, le_refl]

section LocalRegularity

variable {E : Type*} [PseudoEMetricSpace E]

private theorem locallyLipschitzOn_real_mul
    {s : Set E} {f g : E → ℝ}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x => f x * g x) := by
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) :=
    contDiff_fst.mul contDiff_snd
  apply locallyLipschitzOn_iff_restrict.mpr
  exact hm.locallyLipschitz.comp (hf.restrict.prodMk hg.restrict)

theorem locallyLipschitzOn_mul_exp_neg
    {s : Set E} {a ell : E → ℝ}
    (ha : LocallyLipschitzOn s a) (hell : LocallyLipschitzOn s ell) :
    LocallyLipschitzOn s (fun x => a x * Real.exp (-ell x)) := by
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-t)) := contDiff_id.neg.exp
  have hellExp : LocallyLipschitzOn s (fun x => Real.exp (-ell x)) := by
    apply locallyLipschitzOn_iff_restrict.mpr
    exact he.locallyLipschitz.comp hell.restrict
  exact locallyLipschitzOn_real_mul ha hellExp

theorem locallyLipschitzOn_mul_exp_neg_mul
    {s : Set E} {a ell φ : E → ℝ}
    (ha : LocallyLipschitzOn s a) (hell : LocallyLipschitzOn s ell)
    (hφ : LocallyLipschitzOn s φ) :
    LocallyLipschitzOn s (fun x => a x * Real.exp (-ell x) * φ x) :=
  locallyLipschitzOn_real_mul (locallyLipschitzOn_mul_exp_neg ha hell) hφ

theorem locallyLipschitz_mul_exp_neg_mul_of_tsupport_subset
    {Ω : Set E} (hΩ : IsOpen Ω) {a ell φ : E → ℝ}
    (ha : LocallyLipschitzOn Ω a) (hell : LocallyLipschitzOn Ω ell)
    (hφ : LocallyLipschitzOn Ω φ) (hsupp : tsupport φ ⊆ Ω) :
    LocallyLipschitz (fun x => a x * Real.exp (-ell x) * φ x) := by
  have hψ := locallyLipschitzOn_mul_exp_neg_mul ha hell hφ
  intro x
  by_cases hx : x ∈ Ω
  · obtain ⟨C, U, hU, hC⟩ := hψ hx
    exact ⟨C, U, by simpa only [hΩ.nhdsWithin_eq hx] using hU, hC⟩
  · have hxnot : x ∈ (tsupport φ)ᶜ := fun hs => hx (hsupp hs)
    refine ⟨0, (tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl.mem_nhds hxnot, ?_⟩
    intro y hy z hz
    have hyzero : φ y = 0 := by
      by_contra hne
      exact hy (subset_tsupport φ hne)
    have hzzero : φ z = 0 := by
      by_contra hne
      exact hz (subset_tsupport φ hne)
    simp only [hyzero, hzzero, mul_zero, edist_self, ENNReal.coe_zero, zero_mul, le_refl]

end LocalRegularity

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_mul_exp_neg
    {a ell : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hell : DifferentiableAt ℝ ell x) :
    fderiv ℝ (fun y => a y * Real.exp (-ell y)) x =
      Real.exp (-ell x) • fderiv ℝ a x -
        (a x * Real.exp (-ell x)) • fderiv ℝ ell x := by
  simpa only [Pi.mul_apply, Pi.neg_apply, smul_neg, smul_smul, sub_eq_add_neg, add_comm] using
    (ha.hasFDerivAt.fun_mul hell.hasFDerivAt.neg.exp).fderiv

section Haar

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem ae_differentiableAt_of_locallyLipschitzOn_compact_closure
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) :
    ∀ᵐ x ∂μ.restrict Ω, DifferentiableAt ℝ f x := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact hΩc
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    (hC.mono subset_closure).ae_differentiableWithinAt (μ := μ) hΩ.measurableSet]
      with x hx hdx
  exact hdx.differentiableAt (hΩ.mem_nhds hx)

theorem ae_fderiv_mul_exp_neg_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {a ell : E → ℝ} (ha : LocallyLipschitzOn (closure Ω) a)
    (hell : LocallyLipschitzOn (closure Ω) ell) :
    (fun x => fderiv ℝ (fun y => a y * Real.exp (-ell y)) x)
      =ᵐ[μ.restrict Ω]
        (fun x => Real.exp (-ell x) • fderiv ℝ a x -
          (a x * Real.exp (-ell x)) • fderiv ℝ ell x) := by
  filter_upwards [ae_differentiableAt_of_locallyLipschitzOn_compact_closure
    hΩ hΩc ha, ae_differentiableAt_of_locallyLipschitzOn_compact_closure
    hΩ hΩc hell] with x hax hellx
  exact fderiv_mul_exp_neg hax hellx

theorem ae_fderiv_mul_exp_neg_mul_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {a ell φ : E → ℝ} (ha : LocallyLipschitzOn (closure Ω) a)
    (hell : LocallyLipschitzOn (closure Ω) ell)
    (hφ : LocallyLipschitzOn (closure Ω) φ) :
    (fun x => fderiv ℝ (fun y => a y * Real.exp (-ell y) * φ y) x)
      =ᵐ[μ.restrict Ω]
        (fun x => (a x * Real.exp (-ell x)) • fderiv ℝ φ x +
          φ x • fderiv ℝ (fun y => a y * Real.exp (-ell y)) x) := by
  filter_upwards [ae_differentiableAt_of_locallyLipschitzOn_compact_closure
    hΩ hΩc (locallyLipschitzOn_mul_exp_neg ha hell),
    ae_differentiableAt_of_locallyLipschitzOn_compact_closure
      hΩ hΩc hφ] with x hux hφx
  exact fderiv_fun_mul hux hφx

theorem ae_fderiv_mul_exp_neg_mul_expanded_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {a ell φ : E → ℝ} (ha : LocallyLipschitzOn (closure Ω) a)
    (hell : LocallyLipschitzOn (closure Ω) ell)
    (hφ : LocallyLipschitzOn (closure Ω) φ) :
    (fun x => fderiv ℝ (fun y => a y * Real.exp (-ell y) * φ y) x)
      =ᵐ[μ.restrict Ω]
        (fun x => (a x * Real.exp (-ell x)) • fderiv ℝ φ x +
          φ x • (Real.exp (-ell x) • fderiv ℝ a x -
            (a x * Real.exp (-ell x)) • fderiv ℝ ell x)) := by
  filter_upwards [ae_fderiv_mul_exp_neg_mul_of_locallyLipschitzOn hΩ hΩc ha hell hφ,
    ae_fderiv_mul_exp_neg_of_locallyLipschitzOn hΩ hΩc ha hell] with x hψ hu
  exact hψ.trans (congrArg (fun L =>
    (a x * Real.exp (-ell x)) • fderiv ℝ φ x + φ x • L) hu)

end Haar

end Derivatives

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/LocallyLipschitzExponentialProduct.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/WeightedTimeDerivative.lean ======
section



noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace LocallyLipschitzOn

variable {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {a b : ℝ}

theorem absolutelyContinuousOnInterval
    (hf : LocallyLipschitzOn (uIcc a b) f) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

end LocallyLipschitzOn

namespace AbsolutelyContinuousOnInterval

variable {f rho phi v c : ℝ → ℝ} {a b : ℝ}

theorem integral_weighted_deriv_mul
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hrho : AbsolutelyContinuousOnInterval rho a b)
    (hphi : AbsolutelyContinuousOnInterval phi a b)
    (hv : v =ᵐ[volume.restrict (uIoc a b)] deriv f)
    (hrhoDeriv : deriv rho =ᵐ[volume.restrict (uIoc a b)] fun t => c t * rho t) :
    (∫ t in a..b, rho t * (v t + c t * f t) * phi t) =
      rho b * f b * phi b - rho a * f a * phi a -
        ∫ t in a..b, rho t * f t * deriv phi t := by
  have hbase := (hrho.fun_mul hf).integral_mul_deriv_eq_deriv_mul hphi
  have hderiv : (∫ t in a..b, deriv (fun s => rho s * f s) t * phi t) =
      ∫ t in a..b, rho t * (v t + c t * f t) * phi t := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hv, hrhoDeriv, ae_restrict_of_ae hf.ae_differentiableAt,
      ae_restrict_of_ae hrho.ae_differentiableAt,
      ae_restrict_mem measurableSet_uIoc] with t hvt hrt hft hrhot ht
    have hmul := (hrhot (uIoc_subset_uIcc ht)).hasDerivAt.mul
      (hft (uIoc_subset_uIcc ht)).hasDerivAt
    change HasDerivAt (fun s => rho s * f s) _ t at hmul
    rw [hmul.deriv, hrt, ← hvt]
    ring
  rw [hderiv] at hbase
  linarith only [hbase]

theorem integral_weighted_deriv_mul_eq_neg
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hrho : AbsolutelyContinuousOnInterval rho a b)
    (hphi : AbsolutelyContinuousOnInterval phi a b)
    (hv : v =ᵐ[volume.restrict (uIoc a b)] deriv f)
    (hrhoDeriv : deriv rho =ᵐ[volume.restrict (uIoc a b)] fun t => c t * rho t)
    (hleft : phi a = 0) (hright : phi b = 0) :
    (∫ t in a..b, rho t * (v t + c t * f t) * phi t) =
      -(∫ t in a..b, rho t * f t * deriv phi t) := by
  simpa only [hleft, hright, mul_zero, sub_zero, zero_sub] using
    hf.integral_weighted_deriv_mul hrho hphi hv hrhoDeriv

end AbsolutelyContinuousOnInterval

namespace DifferentialGeometry.Analysis

variable {X : Type*} [MeasurableSpace X] {mu : Measure X} [SFinite mu]
  {u rho phi v c : ℝ → X → ℝ} {a b : ℝ}

theorem integral_integral_weighted_time_deriv
    (hu : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => u t x) a b)
    (hrho : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => rho t x) a b)
    (hphi : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => phi t x) a b)
    (hv : ∀ᵐ x ∂mu, (fun t => v t x) =ᵐ[volume.restrict (uIoc a b)]
      deriv (fun t => u t x))
    (hrhoDeriv : ∀ᵐ x ∂mu, deriv (fun t => rho t x) =ᵐ[volume.restrict (uIoc a b)]
      fun t => c t x * rho t x)
    (hboundary : ∀ᵐ x ∂mu, phi a x = 0 ∧ phi b x = 0)
    (hleft : Integrable (fun p : ℝ × X =>
      rho p.1 p.2 * (v p.1 p.2 + c p.1 p.2 * u p.1 p.2) * phi p.1 p.2)
      ((volume.restrict (uIoc a b)).prod mu))
    (hright : Integrable (fun p : ℝ × X =>
      rho p.1 p.2 * u p.1 p.2 * deriv (fun t => phi t p.2) p.1)
      ((volume.restrict (uIoc a b)).prod mu)) :
    (∫ t in a..b, ∫ x, rho t x * (v t x + c t x * u t x) * phi t x ∂mu) =
      -(∫ t in a..b, ∫ x, rho t x * u t x * deriv (fun s => phi s x) t ∂mu) := by
  rw [intervalIntegral_integral_swap hleft, intervalIntegral_integral_swap hright,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hu, hrho, hphi, hv, hrhoDeriv, hboundary]
    with x hux hrhox hphix hvx hrhoDerivx hboundaryx
  exact hux.integral_weighted_deriv_mul_eq_neg hrhox hphix hvx hrhoDerivx
    hboundaryx.1 hboundaryx.2

theorem integral_integral_weighted_time_deriv_of_locallyLipschitzOn
    (hu : ∀ᵐ x ∂mu, LocallyLipschitzOn (uIcc a b) (fun t => u t x))
    (hrho : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => rho t x) a b)
    (hphi : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => phi t x) a b)
    (hrhoDeriv : ∀ᵐ x ∂mu, deriv (fun t => rho t x) =ᵐ[volume.restrict (uIoc a b)]
      fun t => c t x * rho t x)
    (hboundary : ∀ᵐ x ∂mu, phi a x = 0 ∧ phi b x = 0)
    (hleft : Integrable (fun p : ℝ × X => rho p.1 p.2 *
      (deriv (fun t => u t p.2) p.1 + c p.1 p.2 * u p.1 p.2) * phi p.1 p.2)
      ((volume.restrict (uIoc a b)).prod mu))
    (hright : Integrable (fun p : ℝ × X =>
      rho p.1 p.2 * u p.1 p.2 * deriv (fun t => phi t p.2) p.1)
      ((volume.restrict (uIoc a b)).prod mu)) :
    (∫ t in a..b, ∫ x, rho t x *
      (deriv (fun s => u s x) t + c t x * u t x) * phi t x ∂mu) =
      -(∫ t in a..b, ∫ x, rho t x * u t x * deriv (fun s => phi s x) t ∂mu) :=
  integral_integral_weighted_time_deriv
    (hu.mono fun _ hx => hx.absolutelyContinuousOnInterval) hrho hphi
    (Eventually.of_forall fun _ => Filter.EventuallyEq.rfl) hrhoDeriv hboundary hleft hright

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/WeightedTimeDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquation/ExponentialTransform.lean ======
section



noncomputable section

namespace DifferentialGeometry.Analysis

open Filter MeasureTheory Set
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {mu : Measure E} [SFinite mu]

theorem integral_exp_neg_mul_time_deriv_add_cometric_nonneg
    {a b : ℝ} (hab : a ≤ b) {Ω : Set (ℝ × E)}
    (w c : ℝ → ℝ) (ell rho R phi : ℝ × E → ℝ)
    (B : ℝ × E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hw : ∀ z ∈ Ω, 0 ≤ w z.1)
    (hwLip : LocallyLipschitzOn Ω (fun z ↦ w z.1))
    (hellLip : LocallyLipschitzOn Ω ell)
    (hwTime : LocallyLipschitzOn (uIcc a b) w)
    (hellTime : ∀ᵐ x ∂mu,
      LocallyLipschitzOn (uIcc a b) (fun t ↦ ell (t, x)))
    (hwDeriv : ∀ᵐ t ∂volume.restrict (uIoc a b), HasDerivAt w (-c t * w t) t)
    (hellDiff : ∀ᵐ z ∂(volume.restrict (uIoc a b)).prod mu,
      DifferentiableAt ℝ (fun t ↦ ell (t, z.2)) z.1 ∧
      DifferentiableAt ℝ (fun x ↦ ell (z.1, x)) z.2)
    (hrho : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t ↦ rho (t, x)) a b)
    (hrhoDeriv : ∀ᵐ x ∂mu,
      deriv (fun t ↦ rho (t, x)) =ᵐ[volume.restrict (uIoc a b)]
        fun t ↦ R (t, x) * rho (t, x))
    (hphi : ContDiff ℝ 1 phi) (hphiCompact : HasCompactSupport phi)
    (hphiSupport : tsupport phi ⊆ Ω) (hphiNonneg : ∀ z, 0 ≤ phi z)
    (hphiBoundary : ∀ᵐ x ∂mu, phi (a, x) = 0 ∧ phi (b, x) = 0)
    (hweak : ∀ psi : ℝ × E → ℝ, LocallyLipschitzOn Ω psi →
      HasCompactSupport psi → tsupport psi ⊆ Ω → (∀ z, 0 ≤ psi z) →
      Integrable (fun z ↦ rho z *
        ((deriv (fun t ↦ ell (t, z.2)) z.1 +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2) - R z + c z.1) * psi z +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ psi (z.1, x)) z.2)))
        ((volume.restrict (uIoc a b)).prod mu) →
      0 ≤ ∫ z, rho z *
        ((deriv (fun t ↦ ell (t, z.2)) z.1 +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2) - R z + c z.1) * psi z +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ psi (z.1, x)) z.2))
        ∂(volume.restrict (uIoc a b)).prod mu)
    (hspace : Integrable (fun z ↦ rho z * (w z.1 * Real.exp (-ell z)) *
      B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
        (fderiv ℝ (fun x ↦ phi (z.1, x)) z.2))
      ((volume.restrict (uIoc a b)).prod mu))
    (htime : Integrable (fun z ↦ rho z *
      (deriv (fun t ↦ w t * Real.exp (-ell (t, z.2))) z.1 +
        R z * (w z.1 * Real.exp (-ell z))) * phi z)
      ((volume.restrict (uIoc a b)).prod mu))
    (htest : Integrable (fun z ↦ rho z * (w z.1 * Real.exp (-ell z)) *
      deriv (fun t ↦ phi (t, z.2)) z.1)
      ((volume.restrict (uIoc a b)).prod mu)) :
    0 ≤ ∫ z, rho z * (w z.1 * Real.exp (-ell z)) *
      (deriv (fun t ↦ phi (t, z.2)) z.1 +
        B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
          (fderiv ℝ (fun x ↦ phi (z.1, x)) z.2))
      ∂(volume.restrict (uIoc a b)).prod mu := by
  let nu := (volume.restrict (uIoc a b)).prod mu
  let u : ℝ × E → ℝ := fun z ↦ w z.1 * Real.exp (-ell z)
  let psi : ℝ × E → ℝ := fun z ↦ u z * phi z
  let spatial : ℝ × E → ℝ := fun z ↦ rho z * u z *
    B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
      (fderiv ℝ (fun x ↦ phi (z.1, x)) z.2)
  let temporal : ℝ × E → ℝ := fun z ↦ rho z *
    (deriv (fun t ↦ u (t, z.2)) z.1 + R z * u z) * phi z
  let tested : ℝ × E → ℝ := fun z ↦ rho z * u z *
    deriv (fun t ↦ phi (t, z.2)) z.1
  let residual : ℝ × E → ℝ := fun z ↦ rho z *
    ((deriv (fun t ↦ ell (t, z.2)) z.1 +
      B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
        (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2) - R z + c z.1) * psi z +
      B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
        (fderiv ℝ (fun x ↦ psi (z.1, x)) z.2))
  have hpsiLip : LocallyLipschitzOn Ω psi :=
    locallyLipschitzOn_mul_exp_neg_mul hwLip hellLip
      hphi.locallyLipschitz.locallyLipschitzOn
  have hpsiCompact : HasCompactSupport psi := hphiCompact.mul_left
  have hpsiSupport : tsupport psi ⊆ Ω :=
    tsupport_mul_subset_right.trans hphiSupport
  have hpsiNonneg : ∀ z, 0 ≤ psi z :=
    mul_exp_neg_mul_nonneg_of_tsupport_subset hw hphiNonneg hphiSupport
  have hphiSpace (t : ℝ) (x : E) : DifferentiableAt ℝ (fun y ↦ phi (t, y)) x :=
    (hphi.differentiable (by norm_num)).differentiableAt.comp x
      ((differentiableAt_const (c := t)).prodMk differentiableAt_id)
  have hnormProd : ∀ᵐ z ∂nu, HasDerivAt w (-c z.1 * w z.1) z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hwDeriv
  have hresidual : residual =ᵐ[nu] fun z ↦ spatial z - temporal z := by
    filter_upwards [hellDiff, hnormProd] with z hz hwz
    have huSpace : DifferentiableAt ℝ (fun x ↦ u (z.1, x)) z.2 :=
      (differentiableAt_const (c := w z.1)).mul hz.2.neg.exp
    have huDeriv : fderiv ℝ (fun x ↦ u (z.1, x)) z.2 =
        -(u z • fderiv ℝ (fun x ↦ ell (z.1, x)) z.2) := by
      simpa only [u, fderiv_const_apply, smul_zero, zero_sub] using
        fderiv_mul_exp_neg (differentiableAt_const (c := w z.1)) hz.2
    have hpsiDeriv : fderiv ℝ (fun x ↦ psi (z.1, x)) z.2 =
        u z • fderiv ℝ (fun x ↦ phi (z.1, x)) z.2 +
          phi z • (-(u z • fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)) := by
      rw [show (fun x ↦ psi (z.1, x)) =
        (fun x ↦ u (z.1, x) * phi (z.1, x)) from rfl]
      rw [fderiv_fun_mul huSpace (hphiSpace z.1 z.2), huDeriv]
    have huTimeDeriv : deriv (fun t ↦ u (t, z.2)) z.1 =
        -u z * (deriv (fun t ↦ ell (t, z.2)) z.1 + c z.1) := by
      have hh := hwz.mul hz.1.hasDerivAt.neg.exp
      change HasDerivAt (fun t => u (t, z.2)) _ z.1 at hh
      rw [hh.deriv]
      dsimp only [u, Pi.neg_apply]
      ring
    dsimp only [residual, spatial, temporal]
    rw [hpsiDeriv, huTimeDeriv]
    dsimp only [psi]
    simp only [map_add, map_smul, map_neg, smul_eq_mul]
    ring
  have hspatial : Integrable spatial nu := hspace
  have htemporal : Integrable temporal nu := htime
  have htested : Integrable tested nu := htest
  have hresInt : Integrable residual nu :=
    (hspatial.sub htemporal).congr hresidual.symm
  have hnonneg : 0 ≤ ∫ z, residual z ∂nu :=
    hweak psi hpsiLip hpsiCompact hpsiSupport hpsiNonneg hresInt
  have huLip : ∀ᵐ x ∂mu,
      LocallyLipschitzOn (uIcc a b) (fun t ↦ u (t, x)) :=
    hellTime.mono fun x hx ↦ locallyLipschitzOn_mul_exp_neg hwTime hx
  have hphiTime : ∀ᵐ x ∂mu,
      AbsolutelyContinuousOnInterval (fun t ↦ phi (t, x)) a b := by
    apply Eventually.of_forall
    intro x
    have hc : ContDiff ℝ 1 (fun t ↦ phi (t, x)) :=
      hphi.comp (contDiff_id.prodMk contDiff_const)
    exact hc.locallyLipschitz.locallyLipschitzOn.absolutelyContinuousOnInterval
  have hparts := integral_integral_weighted_time_deriv_of_locallyLipschitzOn
    huLip hrho hphiTime hrhoDeriv hphiBoundary htime htest
  have htemporalEq : (∫ z, temporal z ∂nu) = -(∫ z, tested z ∂nu) := by
    rw [integral_prod temporal htemporal, integral_prod tested htested]
    simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab,
      temporal, tested, u] using hparts
  have hresEq : (∫ z, residual z ∂nu) =
      (∫ z, spatial z ∂nu) + ∫ z, tested z ∂nu := by
    rw [integral_congr_ae hresidual, integral_sub hspatial htemporal,
      htemporalEq, sub_neg_eq_add]
  rw [hresEq] at hnonneg
  have hfinal : (∫ z, spatial z ∂nu) + ∫ z, tested z ∂nu =
      ∫ z, rho z * u z *
        (deriv (fun t ↦ phi (t, z.2)) z.1 +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ phi (z.1, x)) z.2)) ∂nu := by
    rw [← integral_add hspatial htested]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      dsimp only [spatial, tested]
      ring
  rwa [hfinal] at hnonneg

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquation/ExponentialTransform.lean ======
