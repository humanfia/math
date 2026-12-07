-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Cutoff/SmoothTransition.lean, DifferentialGeometry/Analysis/Calculus/Inverse/RadialProjection.lean, DifferentialGeometry/Topology/Embedding/GraphChartNeighborhood.lean, DifferentialGeometry/Topology/Morse/NormalForm/SaddleCapDerivative.lean, DifferentialGeometry/Topology/Morse/NormalForm/SaddleGraphNeighborhood.lean, DifferentialGeometry/Topology/Diffeomorph/HeightReparametrization.lean, DifferentialGeometry/Topology/Diffeomorph/QuadraticCapProjection.lean, DifferentialGeometry/Topology/Morse/NormalForm/SaddleCutoffProjection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Submission.DG.Analysis.Calculus.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Submission.DG.Analysis.Calculus.Inverse.MonotoneGraph
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Topology.Embedding.Compact
import Submission.DG.Topology.Embedding.GraphNeighborhood
import Submission.DG.Topology.Embedding.Lift
import Submission.DG.Topology.Manifold.PartialDiffeomorph.LeftInverse
import Submission.DG.Analysis.Calculus.Derivative.Coordinates.BoundaryNormalDerivative
import Submission.DG.Analysis.Calculus.Inverse.CoordinateDerivativeEquiv
import Submission.DG.Topology.Morse.NormalForm.Saddle
import Submission.DG.Analysis.ODE.SaddleBandCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Submission.DG.Topology.Manifold.InverseFunction
import Submission.DG.Topology.Diffeomorph.Translation
import Submission.DG.Topology.Diffeomorph.CompactLocalIsotopy
import Submission.DG.Analysis.Calculus.Derivative.Coordinates.JacobianSign
import Submission.DG.Analysis.ODE.QuadraticLevelScaling
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Cutoff/SmoothTransition.lean ======
section


noncomputable section

namespace Real.smoothTransition

theorem integral_zero_one : (∫ x in (0 : ℝ)..1, smoothTransition x) = 1 / 2 := by
  have hcont : IntervalIntegrable smoothTransition MeasureTheory.volume 0 1 :=
    smoothTransition.continuous.intervalIntegrable 0 1
  have hchange :
      (∫ x in (0 : ℝ)..1, smoothTransition (1 - x)) =
        ∫ x in (0 : ℝ)..1, smoothTransition x := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (f := smoothTransition) (a := (0 : ℝ)) (b := 1) 1)
  simp_rw [one_sub] at hchange
  rw [intervalIntegral.integral_sub intervalIntegrable_const hcont] at hchange
  norm_num at hchange ⊢
  linarith

theorem integral_comp_sub_div (a b : ℝ) :
    (∫ x in a..b, smoothTransition ((x - a) / (b - a))) = (b - a) / 2 := by
  by_cases hab : b = a
  · subst b
    simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab
    rw [intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => smoothTransition (x / (b - a))) a]
    rw [intervalIntegral.integral_comp_div smoothTransition hba]
    simp only [sub_self, zero_div, div_self hba, integral_zero_one, smul_eq_mul]
    ring

open Set Filter
open scoped ContDiff Topology

theorem contDiff_one_sub_mul_sub (a b c : ℝ) :
    ContDiff ℝ ∞ (fun t => (1 - Real.smoothTransition ((t - a) / (b - a))) * (c - t)) :=
  (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a)))).mul
    (contDiff_const.sub contDiff_id)

theorem one_sub_mul_sub_eq_sub {a b c t : ℝ} (hab : a < b) (ht : t ≤ a) :
    (1 - Real.smoothTransition ((t - a) / (b - a))) * (c - t) = c - t := by
  rw [zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (sub_nonneg.mpr hab.le)), sub_zero, one_mul]

theorem one_sub_mul_sub_eq_zero {a b c t : ℝ} (hab : a < b) (ht : b ≤ t) :
    (1 - Real.smoothTransition ((t - a) / (b - a))) * (c - t) = 0 := by
  rw [one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)), sub_self, zero_mul]

theorem one_sub_mul_sub_nonneg {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) (t : ℝ) :
    0 ≤ (1 - Real.smoothTransition ((t - a) / (b - a))) * (c - t) := by
  by_cases ht : b ≤ t
  · rw [one_sub_mul_sub_eq_zero hab ht]
  · exact mul_nonneg (sub_nonneg.mpr (le_one _))
      (sub_nonneg.mpr ((le_of_not_ge ht).trans hbc))

theorem antitone_one_sub_mul_sub {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) :
    Antitone (fun t => (1 - Real.smoothTransition ((t - a) / (b - a))) * (c - t)) := by
  intro x y hxy
  dsimp only
  by_cases hy : b ≤ y
  · rw [one_sub_mul_sub_eq_zero hab hy]
    exact one_sub_mul_sub_nonneg hab hbc x
  · have hχ := Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy a)
        (sub_nonneg.mpr hab.le))
    exact mul_le_mul (sub_le_sub_left hχ 1) (sub_le_sub_left hxy c)
      (sub_nonneg.mpr ((le_of_not_ge hy).trans hbc)) (sub_nonneg.mpr (le_one _))

theorem strictAntiOn_one_sub_mul_sub {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) :
    StrictAntiOn (fun t => (1 - Real.smoothTransition ((t - a) / (b - a))) * (c - t))
      (Iio b) := by
  intro x _ y hy hxy
  dsimp only
  change y < b at hy
  have hχ := Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy.le a)
      (sub_nonneg.mpr hab.le))
  have hyχ : 0 < 1 - Real.smoothTransition ((y - a) / (b - a)) :=
    sub_pos.mpr (lt_one_of_lt_one ((div_lt_one (sub_pos.mpr hab)).mpr (by linarith)))
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_left hxy c) hyχ).trans_le
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hχ 1)
      (sub_nonneg.mpr (hxy.le.trans (hy.le.trans hbc))))

theorem deriv_one_sub_mul_sub_nonpos {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) (t : ℝ) :
    deriv (fun x => (1 - Real.smoothTransition ((x - a) / (b - a))) * (c - x)) t ≤ 0 :=
  (antitone_one_sub_mul_sub hab hbc).deriv_nonpos

theorem deriv_one_sub_mul_sub_neg {a b c t : ℝ} (hab : a < b) (hbc : b ≤ c) (ht : t < b) :
    deriv (fun x => (1 - Real.smoothTransition ((x - a) / (b - a))) * (c - x)) t < 0 := by
  have hχ := (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff
    ).differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_id t).sub_const a).div_const (b - a))
  have hA := (hχ.const_sub 1).mul ((hasDerivAt_id t).const_sub c)
  have heq : deriv (fun x => (1 - Real.smoothTransition ((x - a) / (b - a))) * (c - x)) t =
      -(deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a))) * (c - t) +
        (1 - Real.smoothTransition ((t - a) / (b - a))) * (-1) := by
    simpa only [Function.comp_def, id_eq, Pi.mul_def] using hA.deriv
  rw [heq]
  have hd : 0 ≤ deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a)) :=
    mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)
  have hct : 0 ≤ c - t := sub_nonneg.mpr (ht.le.trans hbc)
  have hχlt : Real.smoothTransition ((t - a) / (b - a)) < 1 :=
    lt_one_of_lt_one ((div_lt_one (sub_pos.mpr hab)).mpr (by linarith))
  nlinarith [mul_nonneg hd hct]

theorem deriv_one_sub_mul_sub_eq_neg_one {a b c t : ℝ} (hab : a < b) (ht : t < a) :
    deriv (fun x => (1 - Real.smoothTransition ((x - a) / (b - a))) * (c - x)) t = -1 := by
  have hlocal : (fun x => (1 - Real.smoothTransition ((x - a) / (b - a))) * (c - x))
      =ᶠ[𝓝 t] (fun x => c - x) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact one_sub_mul_sub_eq_sub hab hx.le
  rw [hlocal.deriv_eq]
  exact ((hasDerivAt_id t).const_sub c).deriv

end Real.smoothTransition
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Cutoff/SmoothTransition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Inverse/RadialProjection.lean ======
section


open Set Metric Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

private theorem pos_of_eq_zero_of_deriv_neg_at_zeros
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hneg : ∀ t ∈ Icc a b, f t = 0 → deriv f t < 0)
    (hb : f b = 0) : 0 < f a := by
  by_contra hn
  have ha : f a ≤ 0 := le_of_not_gt hn
  have hnonpos : ∀ t ∈ Icc a b, f t ≤ 0 := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨ht.1, ht.2.le⟩).hasDerivAt.hasDerivWithinAt)
      (B := fun _ => (0 : ℝ)) (B' := fun _ => (0 : ℝ))
      ha (fun t => hasDerivAt_const t 0)
    intro t ht ht0
    exact hneg t ⟨ht.1, ht.2.le⟩ ht0
  have hlim : Tendsto (slope f b) (𝓝[<] b) (𝓝 (deriv f b)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show b ∉ Iio b from lt_irrefl b)).mp
      (hf b ⟨hab.le, le_rfl⟩).hasDerivAt.hasDerivWithinAt
  have hge : 0 ≤ deriv f b := by
    apply ge_of_tendsto hlim
    filter_upwards [Ico_mem_nhdsLT hab] with t ht
    rw [slope_def_field, hb, sub_zero]
    exact div_nonneg_of_nonpos (hnonpos t ⟨ht.1, ht.2.le⟩) (sub_neg.mpr ht.2).le
  exact (not_lt_of_ge hge) (hneg b ⟨hab.le, le_rfl⟩ hb)

private theorem eq_of_eq_zero_of_deriv_neg_at_zeros
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hneg : ∀ t ∈ Icc a b, f t = 0 → deriv f t < 0)
    (ha : f a = 0) (hb : f b = 0) : a = b := by
  rcases lt_or_eq_of_le hab with hlt | heq
  · exact ((ne_of_gt (pos_of_eq_zero_of_deriv_neg_at_zeros hlt hf hneg hb)) ha).elim
  · exact heq

private theorem exists_pos_mul_add_neg_on_isCompact
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ x ∈ K, g x ≤ 0) (hf0 : ∀ x ∈ K, g x = 0 → f x < 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ, ∀ x ∈ K, μ * f x + g x < 0 := by
  let K₀ := K ∩ {x | 0 ≤ f x}
  have hK₀ : IsCompact K₀ := hK.inter_right (isClosed_le continuous_const hf)
  have hevent : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x ∈ K₀, μ * f x + g x < 0 := by
    apply hK₀.eventually_forall_of_forall_eventually
    intro x hx
    have hneg : g x < 0 := lt_of_le_of_ne (hg0 x hx.1) (fun heq =>
      (not_lt_of_ge hx.2) (hf0 x hx.1 heq))
    have hc : Continuous (fun q : ℝ × X => q.1 * f q.2 + g q.2) :=
      (continuous_fst.mul (hf.comp continuous_snd)).add (hg.comp continuous_snd)
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hneg)
  obtain ⟨δ, hδ, hδbound⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨δ, hδ, fun μ hμ x hx => ?_⟩
  by_cases hfx : 0 ≤ f x
  · exact hδbound (by simpa [Real.dist_eq, abs_of_pos hμ.1] using hμ.2) x ⟨hx, hfx⟩
  · have hneg := mul_neg_of_pos_of_neg hμ.1 (lt_of_not_ge hfx)
    linarith [hg0 x hx]

theorem exists_injOn_exp_smul_zero_set_and_fderiv_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y) (hYX : Y ⊆ interior X)
    {a b : ℝ}
    (hvertical : ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) ≤ 0)
    (hboundary : ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) = 0 →
      fderiv ℝ F p (p.1, 0) < 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      InjOn (fun p : E × ℝ => Real.exp (-μ * p.2) • p.1)
        {p | p.1 ∈ Y ∧ p.2 ∈ Icc a b ∧ F p = 0} ∧
      ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (μ • p.1, 1) < 0 := by
  let K : Set (E × ℝ) := (X ×ˢ Icc a b) ∩ {p | F p = 0}
  have hK : IsCompact K := (hX.prod isCompact_Icc).inter_right
    (isClosed_eq hF.continuous continuous_const)
  have hDf : Continuous (fun p : E × ℝ => fderiv ℝ F p (p.1, 0)) :=
    (hF.continuous_fderiv (by simp)).clm_apply (continuous_fst.prodMk continuous_const)
  have hDt : Continuous (fun p : E × ℝ => fderiv ℝ F p (0, 1)) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨δ₁, hδ₁, hnegative⟩ := exists_pos_mul_add_neg_on_isCompact hK hDf hDt
    (fun p hp => hvertical p hp.1 hp.2)
    (fun p hp => hboundary p hp.1 hp.2)
  let L : Set (E × (ℝ × ℝ)) := Y ×ˢ (Icc a b ×ˢ Icc a b)
  have hL : IsCompact L := hY.prod (isCompact_Icc.prod isCompact_Icc)
  have hnear : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ p ∈ L,
      Real.exp (μ * (p.2.2 - p.2.1)) • p.1 ∈ interior X := by
    apply hL.eventually_forall_of_forall_eventually
    intro p hp
    have hcont : Continuous (fun q : ℝ × (E × (ℝ × ℝ)) =>
        Real.exp (q.1 * (q.2.2.2 - q.2.2.1)) • q.2.1) := by fun_prop
    exact (isOpen_interior.preimage hcont).mem_nhds (by simpa using hYX hp.1)
  obtain ⟨δ₂, hδ₂, hδ₂bound⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ => ?_⟩
  have hμ₁ : μ ∈ Ioo (0 : ℝ) δ₁ := ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  have hμ₂ : dist μ 0 < δ₂ := by
    simpa [Real.dist_eq, abs_of_pos hμ.1] using hμ.2.trans_le (min_le_right δ₁ δ₂)
  have hequal : ∀ p ∈ {p : E × ℝ | p.1 ∈ Y ∧ p.2 ∈ Icc a b ∧ F p = 0},
      ∀ q ∈ {p : E × ℝ | p.1 ∈ Y ∧ p.2 ∈ Icc a b ∧ F p = 0},
      p.2 ≤ q.2 → Real.exp (-μ * p.2) • p.1 = Real.exp (-μ * q.2) • q.1 → p = q := by
    intro p hp q hq hpq heq
    let z : ℝ → E := fun t => Real.exp (μ * (t - p.2)) • p.1
    have hz₀ : z p.2 = p.1 := by simp [z]
    have hz₁ : z q.2 = q.1 := by
      have heq' := congrArg (fun x : E => Real.exp (μ * q.2) • x) heq
      simpa only [smul_smul, ← Real.exp_add, show μ * q.2 + -μ * p.2 = μ * (q.2 - p.2) by ring,
        show μ * q.2 + -μ * q.2 = 0 by ring, Real.exp_zero, one_smul] using heq'
    have hzd (t : ℝ) : HasDerivAt z (μ • z t) t := by
      have hd := ((((hasDerivAt_id t).sub_const p.2).const_mul μ).exp).smul_const p.1
      convert hd using 1 <;> simp [z, smul_smul, mul_comm]
    let f : ℝ → ℝ := fun t => F (z t, t)
    have hfd (t : ℝ) : HasDerivAt f
        (μ * fderiv ℝ F (z t, t) (z t, 0) + fderiv ℝ F (z t, t) (0, 1)) t := by
      have hd := (hF.differentiable (by simp) (z t, t)).hasFDerivAt.comp_hasDerivAt t
        (f := fun s => (z s, s)) (HasDerivAt.prodMk (hzd t) (hasDerivAt_id t))
      have hv : (μ • z t, (1 : ℝ)) = μ • (z t, (0 : ℝ)) + (0, 1) := by
        ext <;> simp
      convert hd using 1 <;> first | rfl | rw [hv, map_add, map_smul, smul_eq_mul]
    have ht : p.2 = q.2 := eq_of_eq_zero_of_deriv_neg_at_zeros hpq
      (fun t _ => (hfd t).differentiableAt) (fun t ht ht0 => by
        have htI : t ∈ Icc a b := ⟨hp.2.1.1.trans ht.1, ht.2.trans hq.2.1.2⟩
        have hzX : z t ∈ X := interior_subset
          (hδ₂bound hμ₂ (p.1, p.2, t) ⟨hp.1, hp.2.1, htI⟩)
        rw [(hfd t).deriv]
        exact hnegative μ hμ₁ (z t, t) ⟨⟨hzX, htI⟩, ht0⟩)
      (by dsimp only [f]; rw [hz₀]; exact hp.2.2)
      (by dsimp only [f]; rw [hz₁]; exact hq.2.2)
    exact Prod.ext (by rw [← hz₀, ht, hz₁]) ht
  refine ⟨?_, ?_⟩
  · intro p hp q hq heq
    rcases le_total p.2 q.2 with hpq | hqp
    · exact hequal p hp q hq hpq heq
    · exact (hequal q hq p hp hqp heq.symm).symm
  · intro p hp hz
    have hv : (μ • p.1, (1 : ℝ)) = μ • (p.1, (0 : ℝ)) + (0, 1) := by
      ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul]
    exact hnegative μ hμ₁ p ⟨hp, hz⟩


theorem exists_injOn_exp_smul_zero_set
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y) (hYX : Y ⊆ interior X)
    {a b : ℝ}
    (hvertical : ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) ≤ 0)
    (hboundary : ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) = 0 →
      fderiv ℝ F p (p.1, 0) < 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      InjOn (fun p : E × ℝ => Real.exp (-μ * p.2) • p.1)
        {p | p.1 ∈ Y ∧ p.2 ∈ Icc a b ∧ F p = 0} := by
  obtain ⟨δ, hδ, hspec⟩ := exists_injOn_exp_smul_zero_set_and_fderiv_neg
    hF hX hY hYX hvertical hboundary
  exact ⟨δ, hδ, fun μ hμ => (hspec μ hμ).1⟩

private theorem vertical_radial_fderiv_add_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f κ : E → ℝ} {A : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hκ : ContDiff ℝ 1 κ) (hA : ContDiff ℝ 1 A)
    (hκnonneg : ∀ x, 0 ≤ κ x)
    {X : Set E}
    {a b : ℝ} (hA' : ∀ t ∈ Icc a b, deriv A t ≤ 0)
    (hAz : ∀ t ∈ Icc a b, deriv A t = 0 → A t = 0)
    (hboundary : ∀ x ∈ X, f x = 0 → fderiv ℝ f x x < 0) :
    let F : E × ℝ → ℝ := fun p => f p.1 + κ p.1 * A p.2
    (∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) ≤ 0) ∧
      ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) = 0 →
        fderiv ℝ F p (p.1, 0) < 0 := by
  intro F
  have hF : ContDiff ℝ 1 F := (hf.comp contDiff_fst).add
    ((hκ.comp contDiff_fst).mul (hA.comp contDiff_snd))
  have hvert (p : E × ℝ) : fderiv ℝ F p (0, 1) = κ p.1 * deriv A p.2 := by
    have h₁ := (hF.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      (f := fun t => (p.1, t)) ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have h₂ := ((hA.differentiable (by simp) p.2).hasDerivAt.const_mul (κ p.1)).const_add (f p.1)
    exact h₁.unique h₂
  have hhor (p : E × ℝ) (x : E) :
      fderiv ℝ F p (x, 0) = fderiv ℝ f p.1 x + A p.2 * fderiv ℝ κ p.1 x := by
    have h₁ := (hF.differentiable (by simp) p).hasFDerivAt.comp p.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    have h₂ := (hf.differentiable (by simp) p.1).hasFDerivAt.add
      ((hκ.differentiable (by simp) p.1).hasFDerivAt.mul_const (A p.2))
    have heq := congrArg (fun L : E →L[ℝ] ℝ => L x) (h₁.unique h₂)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.id_apply, zero_apply, add_apply,
      smul_apply, smul_eq_mul] using heq
  refine ⟨?_, ?_⟩
  · intro p hp _
    rw [hvert]
    exact mul_nonpos_of_nonneg_of_nonpos (hκnonneg p.1) (hA' p.2 hp.2)
  · intro p hp hzero hvzero
    rw [hvert] at hvzero
    have hz : A p.2 = 0 ∨ κ p.1 = 0 := (mul_eq_zero.mp hvzero).elim Or.inr
      (fun h => Or.inl (hAz p.2 hp.2 h))
    have hfzero : f p.1 = 0 := by
      change f p.1 + κ p.1 * A p.2 = 0 at hzero
      rcases hz with ha | hk
      · simpa only [ha, mul_zero, add_zero] using hzero
      · simpa only [hk, zero_mul, add_zero] using hzero
    rw [hhor]
    have hproduct : A p.2 * fderiv ℝ κ p.1 p.1 = 0 := by
      rcases hz with ha | hk
      · rw [ha, zero_mul]
      · have hmin : IsLocalMin κ p.1 := Filter.Eventually.of_forall (fun x => by
          change κ p.1 ≤ κ x
          rw [hk]
          exact hκnonneg x)
        rw [hmin.fderiv_eq_zero, zero_apply, mul_zero]
    rw [hproduct, add_zero]
    exact hboundary p.1 hp.1 hfzero


theorem exists_injOn_exp_smul_add_mul_zero_set
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f κ : E → ℝ} {A : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hκ : ContDiff ℝ 1 κ) (hA : ContDiff ℝ 1 A)
    (hκnonneg : ∀ x, 0 ≤ κ x)
    {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y) (hYX : Y ⊆ interior X)
    {a b : ℝ} (hA' : ∀ t ∈ Icc a b, deriv A t ≤ 0)
    (hAz : ∀ t ∈ Icc a b, deriv A t = 0 → A t = 0)
    (hboundary : ∀ x ∈ X, f x = 0 → fderiv ℝ f x x < 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      InjOn (fun p : E × ℝ => Real.exp (-μ * p.2) • p.1)
        {p | p.1 ∈ Y ∧ p.2 ∈ Icc a b ∧ f p.1 + κ p.1 * A p.2 = 0} := by
  let F : E × ℝ → ℝ := fun p => f p.1 + κ p.1 * A p.2
  have hF : ContDiff ℝ 1 F := (hf.comp contDiff_fst).add
    ((hκ.comp contDiff_fst).mul (hA.comp contDiff_snd))
  obtain ⟨hv, hr⟩ := vertical_radial_fderiv_add_mul hf hκ hA hκnonneg hA' hAz hboundary
  exact exists_injOn_exp_smul_zero_set hF hX hY hYX hv hr

theorem exists_contDiffOn_exp_smul_zero_set_graph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y) (hYX : Y ⊆ interior X)
    {a b : ℝ}
    (hvertical : ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) ≤ 0)
    (hboundary : ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) = 0 →
      fderiv ℝ F p (p.1, 0) < 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      ∃ O : Set E, IsOpen O ∧ ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧
        {p : E × ℝ | Real.exp (μ * p.2) • p.1 ∈ interior Y ∧ p.2 ∈ Ioo a b ∧
          F (Real.exp (μ * p.2) • p.1, p.2) = 0} =
            {p : E × ℝ | p.1 ∈ O ∧ p.2 = g p.1} := by
  obtain ⟨δ, hδ, hspec⟩ := exists_injOn_exp_smul_zero_set_and_fderiv_neg
    (hF.of_le (by simp)) hX hY hYX hvertical hboundary
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  let A : E × ℝ → E × ℝ := fun p => (Real.exp (μ * p.2) • p.1, p.2)
  let W : Set (E × ℝ) := {p | (A p).1 ∈ interior Y ∧ p.2 ∈ Ioo a b}
  have hA : ContDiff ℝ ∞ A := by dsimp [A]; fun_prop
  have hW : IsOpen W := (isOpen_interior.preimage hA.continuous.fst).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hneg (p : E × ℝ) (hp : p ∈ W) (hz : (F ∘ A) p = 0) :
      fderiv ℝ (F ∘ A) p (0, 1) ≠ 0 := by
    have hmap : A p ∈ X ×ˢ Icc a b :=
      ⟨interior_subset (hYX (interior_subset hp.1)), Ioo_subset_Icc_self hp.2⟩
    have hdA : HasDerivAt (fun t => A (p.1, t)) (μ • (A p).1, 1) p.2 := by
      have hd := (((hasDerivAt_id p.2).const_mul μ).exp.smul_const p.1).prodMk
        (hasDerivAt_id p.2)
      convert hd using 1 <;> simp [A, smul_smul, mul_comm]
    have hd := (hF.differentiable (by simp) (A p)).hasFDerivAt.comp_hasDerivAt p.2
      (f := fun t => A (p.1, t)) hdA
    have hd' := ((hF.comp hA).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have heq : fderiv ℝ (F ∘ A) p (0, 1) = fderiv ℝ F (A p) (μ • (A p).1, 1) :=
      hd'.unique hd
    rw [heq]
    exact ((hspec μ hμ).2 (A p) hmap hz).ne
  have hproj (p : E × ℝ) : Real.exp (-μ * (A p).2) • (A p).1 = p.1 := by
    simp only [A, smul_smul, ← Real.exp_add, show -μ * p.2 + μ * p.2 = 0 by ring,
      Real.exp_zero, one_smul]
  have hinj : InjOn (Prod.fst : E × ℝ → E) (W ∩ {p | (F ∘ A) p = 0}) := by
    intro p hp q hq heq
    have he := (hspec μ hμ).1
      (show (A p).1 ∈ Y ∧ (A p).2 ∈ Icc a b ∧ F (A p) = 0 from
        ⟨interior_subset hp.1.1, Ioo_subset_Icc_self hp.1.2, hp.2⟩)
      (show (A q).1 ∈ Y ∧ (A q).2 ∈ Icc a b ∧ F (A q) = 0 from
        ⟨interior_subset hq.1.1, Ioo_subset_Icc_self hq.1.2, hq.2⟩)
      (by change Real.exp (-μ * (A p).2) • (A p).1 = Real.exp (-μ * (A q).2) • (A q).1
          rw [hproj, hproj]; exact heq)
    have ht : (A p).2 = (A q).2 := congrArg Prod.snd he
    exact Prod.ext heq ht
  obtain ⟨O, hO, g, hg, hgraph⟩ := exists_isOpen_contDiffOn_implicit_graph_of_injOn
    (by simp : (∞ : ℕ∞ω) ≠ 0) hW (hF.comp hA).contDiffOn hneg hinj
  refine ⟨O, hO, g, hg, ?_⟩
  rw [← hgraph]
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, W, A, Function.comp_apply, and_assoc]



theorem exists_contDiffOn_exp_smul_add_mul_zero_set_graph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f κ : E → ℝ} {A : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hκ : ContDiff ℝ ∞ κ) (hA : ContDiff ℝ ∞ A)
    (hκnonneg : ∀ x, 0 ≤ κ x)
    {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y) (hYX : Y ⊆ interior X)
    {a b : ℝ} (hA' : ∀ t ∈ Icc a b, deriv A t ≤ 0)
    (hAz : ∀ t ∈ Icc a b, deriv A t = 0 → A t = 0)
    (hboundary : ∀ x ∈ X, f x = 0 → fderiv ℝ f x x < 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      ∃ O : Set E, IsOpen O ∧ ∃ g : E → ℝ, ContDiffOn ℝ ∞ g O ∧
        {p : E × ℝ | Real.exp (μ * p.2) • p.1 ∈ interior Y ∧ p.2 ∈ Ioo a b ∧
          f (Real.exp (μ * p.2) • p.1) + κ (Real.exp (μ * p.2) • p.1) * A p.2 = 0} =
            {p : E × ℝ | p.1 ∈ O ∧ p.2 = g p.1} := by
  let F : E × ℝ → ℝ := fun p => f p.1 + κ p.1 * A p.2
  have hF : ContDiff ℝ ∞ F := (hf.comp contDiff_fst).add
    ((hκ.comp contDiff_fst).mul (hA.comp contDiff_snd))
  obtain ⟨hv, hr⟩ := vertical_radial_fderiv_add_mul
    (hf.of_le (by simp)) (hκ.of_le (by simp)) (hA.of_le (by simp)) hκnonneg hA' hAz hboundary
  exact exists_contDiffOn_exp_smul_zero_set_graph hF hX hY hYX hv hr

theorem exists_exp_smul_eq_imp_mem_of_isCompact
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Continuous f) (hfinj : Function.Injective f)
    {K : Set (E × ℝ)} (hK : IsCompact K) {C : Set E} (hC : IsCompact C)
    {J : Set ℝ} (hJ : IsCompact J) {O : Set E} (hO : IsOpen O)
    (hKO : (Prod.fst '' K) ∩ C ⊆ O) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ, ∀ p ∈ K, ∀ q ∈ C ×ˢ J,
      Real.exp (-μ * p.2) • f p.1 = Real.exp (-μ * q.2) • f q.1 → q.1 ∈ O := by
  let A : Set ((E × ℝ) × (E × ℝ)) := K ×ˢ ((C \ O) ×ˢ J)
  have hA : IsCompact A := hK.prod ((hC.inter_right hO.isClosed_compl).prod hJ)
  let N : Set (ℝ × ((E × ℝ) × (E × ℝ))) := {q |
    Real.exp (-q.1 * q.2.1.2) • f q.2.1.1 ≠
      Real.exp (-q.1 * q.2.2.2) • f q.2.2.1}
  have hN : IsOpen N := isOpen_ne_fun
    (((continuous_fst.neg.mul continuous_snd.fst.snd).rexp).smul
      (hf.comp continuous_snd.fst.fst))
    (((continuous_fst.neg.mul continuous_snd.snd.snd).rexp).smul
      (hf.comp continuous_snd.snd.fst))
  have hzero : ({0} : Set ℝ) ×ˢ A ⊆ N := by
    rintro ⟨μ, p, q⟩ ⟨rfl, hp, hq⟩ heq
    have he : p.1 = q.1 := hfinj (by simpa only [neg_zero, zero_mul, Real.exp_zero, one_smul] using heq)
    exact hq.1.2 (hKO ⟨⟨p, hp, he⟩, hq.1.1⟩)
  obtain ⟨U, V, hU, _, h0U, hAV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hA hN hzero
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU 0 (h0U (mem_singleton 0))
  refine ⟨δ, hδ, ?_⟩
  intro μ hμ p hp q hq heq
  by_contra hqO
  have hμU : μ ∈ U := hδU (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hμ.1] using hμ.2)
  have hneq : (μ, p, q) ∈ N := hUV ⟨hμU, hAV ⟨hp, ⟨hq.1, hqO⟩, hq.2⟩⟩
  exact hneq heq

theorem injOn_exp_smul_sphere_prod
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : F ≃ₜ E) {r μ : ℝ} (hr : r ≠ 0) (hμ : μ ≠ 0) :
    InjOn (fun p : E × ℝ => Real.exp (-μ * p.2) • G.symm p.1)
      ((G '' sphere 0 r) ×ˢ (univ : Set ℝ)) := by
  intro p hp q hq heq
  have hnorm (y : E) (hy : y ∈ G '' sphere 0 r) : ‖G.symm y‖ = r := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [G.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp hx
  have hn := congrArg norm heq
  change ‖Real.exp (-μ * p.2) • G.symm p.1‖ = ‖Real.exp (-μ * q.2) • G.symm q.1‖ at hn
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), hnorm p.1 hp.1, hnorm q.1 hq.1] at hn
  have ht : p.2 = q.2 := by
    have he := Real.exp_injective (mul_right_cancel₀ hr hn)
    exact mul_left_cancel₀ (neg_ne_zero.mpr hμ) he
  apply Prod.ext _ ht
  apply G.symm.injective
  change Real.exp (-μ * p.2) • G.symm p.1 = Real.exp (-μ * q.2) • G.symm q.1 at heq
  rw [ht] at heq
  exact smul_right_injective F (Real.exp_ne_zero _) heq

theorem exists_pos_on_exp_smul_zero_set_trace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y) (hYX : Y ⊆ interior X)
    {a b : ℝ}
    (hvertical : ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) ≤ 0)
    (hboundary : ∀ p ∈ X ×ˢ Icc a b, F p = 0 → fderiv ℝ F p (0, 1) = 0 →
      fderiv ℝ F p (p.1, 0) < 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ, ∀ p ∈ Y ×ˢ Icc a b, F p = 0 →
      ∀ t ∈ Ico a p.2,
        Real.exp (μ * (t - p.2)) • p.1 ∈ interior X ∧
          0 < F (Real.exp (μ * (t - p.2)) • p.1, t) := by
  obtain ⟨δ₁, hδ₁, hneg⟩ := exists_injOn_exp_smul_zero_set_and_fderiv_neg
    hF hX hY hYX hvertical hboundary
  have hnear : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ p ∈ Y ×ˢ (Icc a b ×ˢ Icc a b),
      Real.exp (μ * (p.2.2 - p.2.1)) • p.1 ∈ interior X := by
    apply (hY.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    intro p hp
    have hcont : Continuous (fun q : ℝ × (E × (ℝ × ℝ)) =>
        Real.exp (q.1 * (q.2.2.2 - q.2.2.1)) • q.2.1) := by fun_prop
    exact (isOpen_interior.preimage hcont).mem_nhds (by simpa using hYX hp.1)
  obtain ⟨δ₂, hδ₂, hδ₂bound⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ p hp hpzero t ht => ?_⟩
  have hμ₁ : μ ∈ Ioo (0 : ℝ) δ₁ := ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  have hμ₂ : dist μ 0 < δ₂ := by
    simpa [Real.dist_eq, abs_of_pos hμ.1] using hμ.2.trans_le (min_le_right δ₁ δ₂)
  let z : ℝ → E := fun v => Real.exp (μ * (v - p.2)) • p.1
  have hzX (v : ℝ) (hv : v ∈ Icc a b) : z v ∈ interior X :=
    hδ₂bound hμ₂ (p.1, p.2, v) ⟨hp.1, hp.2, hv⟩
  have hzd (v : ℝ) : HasDerivAt z (μ • z v) v := by
    have hd := ((((hasDerivAt_id v).sub_const p.2).const_mul μ).exp).smul_const p.1
    convert hd using 1 <;> simp [z, smul_smul, mul_comm]
  have hfd (v : ℝ) : HasDerivAt (fun v => F (z v, v))
      (fderiv ℝ F (z v, v) (μ • z v, 1)) v :=
    (hF.differentiable (by simp) (z v, v)).hasFDerivAt.comp_hasDerivAt v
      (f := fun w => (z w, w)) ((hzd v).prodMk (hasDerivAt_id v))
  refine ⟨hzX t ⟨ht.1, ht.2.le.trans hp.2.2⟩, ?_⟩
  apply pos_of_eq_zero_of_deriv_neg_at_zeros ht.2 (fun v _ => (hfd v).differentiableAt)
  · intro v hv hvzero
    have hvab : v ∈ Icc a b := ⟨ht.1.trans hv.1, hv.2.trans hp.2.2⟩
    rw [(hfd v).deriv]
    exact (hneg μ hμ₁).2 (z v, v) ⟨interior_subset (hzX v hvab), hvab⟩ hvzero
  · simpa [z] using hpzero

theorem exists_pos_on_exp_smul_add_mul_zero_set_trace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f κ : E → ℝ} {A : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hκ : ContDiff ℝ 1 κ) (hA : ContDiff ℝ 1 A)
    (hκnonneg : ∀ x, 0 ≤ κ x)
    {X Y : Set E} (hX : IsCompact X) (hY : IsCompact Y) (hYX : Y ⊆ interior X)
    {a b : ℝ} (hA' : ∀ t ∈ Icc a b, deriv A t ≤ 0)
    (hAz : ∀ t ∈ Icc a b, deriv A t = 0 → A t = 0)
    (hboundary : ∀ x ∈ X, f x = 0 → fderiv ℝ f x x < 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ, ∀ p ∈ Y ×ˢ Icc a b, f p.1 + κ p.1 * A p.2 = 0 →
      ∀ t ∈ Ico a p.2,
        Real.exp (μ * (t - p.2)) • p.1 ∈ interior X ∧
          0 < f (Real.exp (μ * (t - p.2)) • p.1) +
            κ (Real.exp (μ * (t - p.2)) • p.1) * A t := by
  have hF : ContDiff ℝ 1 (fun p : E × ℝ => f p.1 + κ p.1 * A p.2) :=
    (hf.comp contDiff_fst).add ((hκ.comp contDiff_fst).mul (hA.comp contDiff_snd))
  obtain ⟨hv, hr⟩ := vertical_radial_fderiv_add_mul hf hκ hA hκnonneg hA' hAz hboundary
  exact exists_pos_on_exp_smul_zero_set_trace hF hX hY hYX hv hr

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Inverse/RadialProjection.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/GraphChartNeighborhood.lean ======
section


open Set Manifold Metric Filter Topology
open scoped Manifold ContDiff

namespace Topology.IsInducing

theorem exists_cthickening_inter_range_eq_graph_of_smooth_parametrization
    {E P F T H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [PseudoMetricSpace T] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × T} (he : IsInducing e)
    (B : P ≃ₘ[ℝ] E) {β : P → M} {U : Set P}
    (hU : IsOpen U) (hβ : ContMDiffOn 𝓘(ℝ, P) I ∞ β U)
    (hefst : ∀ z ∈ U, ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => (e x).1) (β z))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ F)
    {q : P → T} (hgraph : ∀ z ∈ U, e (β z) = (B z, q z))
    {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set (E × T), IsOpen V ∧ (fun z => (B z, q z)) '' U ⊆ V ∧
      V ⊆ (fun z => B.symm z.1) ⁻¹' U ∧
      V ∩ range e = V ∩ {z | z.2 = q (B.symm z.1)} ∧
      e ⁻¹' V = β '' U ∧
      ∃ δ : ℝ, 0 < δ ∧ cthickening δ (e '' (β '' K)) ⊆ V := by
  let G : M → P := fun x => B.symm (e x).1
  have hleft : LeftInvOn G β U := by
    intro z hz
    change B.symm (e (β z)).1 = z
    rw [hgraph z hz]
    exact B.symm_apply_apply z
  obtain ⟨χ, hsource, htarget, hχ, _⟩ := hleft.exists_partialDiffeomorph hU hβ
    (fun z hz => B.symm.contMDiff.contMDiffAt.comp (β z) (hefst z hz)) hdim
  let D : (E × T) ≃ₜ (P × T) := B.symm.toHomeomorph.prodCongr (Homeomorph.refl T)
  have hDe : IsInducing (D ∘ e) := D.isEmbedding.isInducing.comp he
  have hDgraph (z : P) (hz : z ∈ U) : (D ∘ e) (χ z) = (z, q z) := by
    change (B.symm (e (χ z)).1, (e (χ z)).2) = (z, q z)
    rw [hχ, hgraph z hz, B.symm_apply_apply]
  obtain ⟨W, hW, hgraphW, hWU, hWeq⟩ := hDe.exists_isOpen_inter_range_eq_graph
    χ.toOpenPartialHomeomorph hU (fun z hz => hsource.symm ▸ hz) hDgraph
  let V : Set (E × T) := D ⁻¹' W
  have hV : IsOpen V := hW.preimage D.continuous
  have hgraphV : (fun z => (B z, q z)) '' U ⊆ V := by
    rintro p ⟨z, hz, rfl⟩
    change (B.symm (B z), q z) ∈ W
    rw [B.symm_apply_apply]
    exact hgraphW (mem_image_of_mem _ hz)
  have hVU : V ⊆ (fun z => B.symm z.1) ⁻¹' U := fun z hz => (hWU hz).1
  have hVeq : V ∩ range e = V ∩ {z | z.2 = q (B.symm z.1)} := by
    ext z
    constructor
    · rintro ⟨hz, x, hx⟩
      have hm : D z ∈ W ∩ range (D ∘ e) := ⟨hz, x, congrArg D hx⟩
      rw [hWeq] at hm
      exact ⟨hz, hm.2⟩
    · rintro ⟨hz, hq⟩
      have hm : D z ∈ W ∩ {w | w.2 = q w.1} := ⟨hz, hq⟩
      rw [← hWeq] at hm
      obtain ⟨x, hx⟩ := hm.2
      exact ⟨hz, x, D.injective hx⟩
  have hpreV : e ⁻¹' V = β '' U := by
    obtain ⟨O, _, hpreO⟩ := he.isOpen_iff.mp (htarget ▸ χ.open_target)
    apply Subset.antisymm
    · intro x hx
      have hz : B.symm (e x).1 ∈ U := hVU hx
      have hq : (e x).2 = q (B.symm (e x).1) := by
        have hm : e x ∈ V ∩ range e := ⟨hx, mem_range_self x⟩
        rw [hVeq] at hm
        exact hm.2
      have heq : e (β (B.symm (e x).1)) = e x := by
        rw [hgraph _ hz, B.apply_symm_apply]
        exact Prod.ext rfl hq.symm
      have hβO : β (B.symm (e x).1) ∈ e ⁻¹' O := by
        rw [hpreO]
        exact mem_image_of_mem _ hz
      rw [mem_preimage, heq] at hβO
      rw [← hpreO]
      exact hβO
    · rintro x ⟨z, hz, rfl⟩
      change e (β z) ∈ V
      rw [hgraph z hz]
      exact hgraphV (mem_image_of_mem _ hz)
  have himage : IsCompact (e '' (β '' K)) :=
    (hK.image_of_continuousOn (hβ.continuousOn.mono hKU)).image he.continuous
  have himageV : e '' (β '' K) ⊆ V := by
    rintro z ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    rw [hgraph y (hKU hy)]
    exact hgraphV (mem_image_of_mem _ (hKU hy))
  obtain ⟨δ, hδ, hδV⟩ := himage.exists_cthickening_subset_open hV himageV
  exact ⟨V, hV, hgraphV, hVU, hVeq, hpreV, δ, hδ, hδV⟩

theorem exists_prod_closedBall_mem_range_iff_of_smooth_parametrization
    {E P F T H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [PseudoMetricSpace T] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × T} (he : IsInducing e)
    (B : P ≃ₘ[ℝ] E) {β : P → M} {U : Set P}
    (hU : IsOpen U) (hβ : ContMDiffOn 𝓘(ℝ, P) I ∞ β U)
    (hefst : ∀ z ∈ U, ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => (e x).1) (β z))
    (hdim : Module.finrank ℝ P = Module.finrank ℝ F)
    {q : P → T} (hgraph : ∀ z ∈ U, e (β z) = (B z, q z))
    {p : P} (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ t : ℝ, 0 < t ∧ closedBall p r ⊆ U ∧
      (∀ z ∈ closedBall p r, q z ∈ ball (q p) t) ∧
      ∀ z ∈ closedBall p r, ∀ w ∈ closedBall (q p) t,
        (B z, w) ∈ range e ↔ w = q z := by
  let G : M → P := fun x => B.symm (e x).1
  have hleft : LeftInvOn G β U := by
    intro z hz
    change B.symm (e (β z)).1 = z
    rw [hgraph z hz]
    exact B.symm_apply_apply z
  obtain ⟨χ, hsource, _, hχ, _⟩ := hleft.exists_partialDiffeomorph hU hβ
    (fun z hz => B.symm.contMDiff.contMDiffAt.comp (β z) (hefst z hz)) hdim
  let D : (E × T) ≃ₜ (P × T) := B.symm.toHomeomorph.prodCongr (Homeomorph.refl T)
  have hDe : IsInducing (D ∘ e) := D.isEmbedding.isInducing.comp he
  have hDgraph (z : P) (hz : z ∈ U) : (D ∘ e) (χ z) = (z, q z) := by
    change (B.symm (e (χ z)).1, (e (χ z)).2) = (z, q z)
    rw [hχ, hgraph z hz, B.symm_apply_apply]
  have hq : ContinuousAt q p := by
    have hc : ContinuousAt (fun z => (e (β z)).2) p :=
      (he.continuous.continuousAt.comp
        (hβ.continuousOn.continuousAt (hU.mem_nhds hp))).snd
    apply hc.congr
    filter_upwards [hU.mem_nhds hp] with z hz
    exact congrArg Prod.snd (hgraph z hz)
  obtain ⟨r, hr, t, ht, hrU, hqt, hbox⟩ :=
    hDe.exists_prod_closedBall_inter_range_eq_graph χ.toOpenPartialHomeomorph hU
      (fun z hz => hsource.symm ▸ hz) hDgraph hp hq
  refine ⟨r, hr, t, ht, hrU, hqt, ?_⟩
  intro z hz w hw
  constructor
  · rintro ⟨x, hx⟩
    have hm : (z, w) ∈ (closedBall p r ×ˢ closedBall (q p) t) ∩ range (D ∘ e) := by
      refine ⟨⟨hz, hw⟩, x, ?_⟩
      change (B.symm (e x).1, (e x).2) = (z, w)
      rw [hx, B.symm_apply_apply]
    rw [hbox] at hm
    obtain ⟨y, _, hy⟩ := hm
    have hyz : y = z := congrArg Prod.fst hy
    simpa only [hyz] using (congrArg Prod.snd hy).symm
  · intro hwq
    exact ⟨β z, (hgraph z (hrU hz)).trans (Prod.ext rfl hwq.symm)⟩

end Topology.IsInducing

theorem Manifold.IsSmoothEmbedding.exists_isOpen_inter_range_eq_graph
    {E F P H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × F} (he : IsSmoothEmbedding I 𝓘(ℝ, E × F) ∞ e)
    {U : Set E} (hU : IsOpen U) {q : E → F} (hq : ContDiffOn ℝ ∞ q U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (hgraph : (fun y => (y, q y)) '' U ⊆ range e) :
    ∃ V : Set (E × F), IsOpen V ∧ (fun y => (y, q y)) '' U ⊆ V ∧
      V ⊆ U ×ˢ univ ∧ V ∩ range e = V ∩ {z | z.2 = q z.1} := by
  let O : TopologicalSpace.Opens E := ⟨U, hU⟩
  let g : O → E × F := fun y => (y, q y)
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E × F) ∞ g :=
    contMDiff_subtype_val.prodMk_space
      (hq.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun y : O => y.property))
  have hgrange : range g ⊆ range e := by
    rintro z ⟨y, rfl⟩
    exact hgraph (mem_image_of_mem _ y.property)
  let β := he.lift g hgrange
  have hβ : ContMDiff 𝓘(ℝ, E) I ∞ β := he.contMDiff_lift hg hgrange
  have hβgraph (y : O) : e (β y) = (y.val, q y) := he.comp_lift hgrange y
  have hβfst : (fun x => (e x).1) ∘ β = (Subtype.val : O → E) := by
    funext y
    exact congrArg Prod.fst (hβgraph y)
  have hβcomp : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ((fun x => (e x).1) ∘ β) := by
    rw [hβfst]
    exact IsSmoothEmbedding.of_opens O
  have hβemb : IsSmoothEmbedding 𝓘(ℝ, E) I ∞ β :=
    hβcomp.of_comp (by simp) hβ (contDiff_fst.contMDiff.comp he.contMDiff)
  have hβopen : IsOpen (range β) :=
    _root_.Manifold.isOpen_range_of_isSmoothEmbedding
      hdim hβemb
  obtain ⟨W, hW, hpre⟩ := he.isEmbedding.isInducing.isOpen_iff.mp hβopen
  let V : Set (E × F) := W ∩ U ×ˢ univ
  have hV : IsOpen V := hW.inter (hU.prod isOpen_univ)
  have hgraphV : (fun y => (y, q y)) '' U ⊆ V := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨?_, hy, mem_univ _⟩
    have hmem : e (β ⟨y, hy⟩) ∈ W := by
      change β ⟨y, hy⟩ ∈ e ⁻¹' W
      rw [hpre]
      exact mem_range_self _
    simpa only [hβgraph] using hmem
  have hVeq : V ∩ range e = V ∩ {z | z.2 = q z.1} := by
    ext z
    constructor
    · rintro ⟨hz, x, hx⟩
      have hxW : x ∈ e ⁻¹' W := by rw [mem_preimage, hx]; exact hz.1
      rw [hpre] at hxW
      obtain ⟨y, hy⟩ := hxW
      have hyz : (y.val, q y) = z := (hβgraph y).symm.trans ((congrArg e hy).trans hx)
      exact ⟨hz, hyz ▸ rfl⟩
    · rintro ⟨hz, hqz⟩
      exact ⟨hz, β ⟨z.1, hz.2.1⟩, (hβgraph _).trans (Prod.ext rfl hqz.symm)⟩
  exact ⟨V, hV, hgraphV, inter_subset_right, hVeq⟩

theorem Manifold.IsSmoothEmbedding.exists_cthickening_inter_range_eq_graph
    {E F P H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × F} (he : IsSmoothEmbedding I 𝓘(ℝ, E × F) ∞ e)
    {U : Set E} (hU : IsOpen U) {q : E → F} (hq : ContDiffOn ℝ ∞ q U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (hgraph : (fun y => (y, q y)) '' U ⊆ range e)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set (E × F), IsOpen V ∧ (fun y => (y, q y)) '' U ⊆ V ∧
      V ⊆ U ×ˢ univ ∧ V ∩ range e = V ∩ {z | z.2 = q z.1} ∧
      ∃ δ : ℝ, 0 < δ ∧ cthickening δ ((fun y => (y, q y)) '' K) ⊆ V := by
  obtain ⟨V, hV, hgraphV, hVU, hVeq⟩ := he.exists_isOpen_inter_range_eq_graph hU hq hdim hgraph
  have hcompact : IsCompact ((fun y => (y, q y)) '' K) :=
    hK.image_of_continuousOn (continuous_id.continuousOn.prodMk (hq.continuousOn.mono hKU))
  obtain ⟨δ, hδ, hδV⟩ := hcompact.exists_cthickening_subset_open hV
    ((image_mono hKU).trans hgraphV)
  exact ⟨V, hV, hgraphV, hVU, hVeq, δ, hδ, hδV⟩

namespace DifferentialGeometry.Topology

theorem exists_partialDiffeomorph_projection_of_graph_neighborhood
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E ≃ₘ[ℝ] F) (A : (F × ℝ) ≃ₘ[ℝ] (F × ℝ))
    {q : E → ℝ} (hq : ContDiff ℝ ∞ q) {V : Set E} (hV : IsOpen V)
    {g : F → ℝ} {O : Set F} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    {W : Set (F × ℝ)} (hW : IsOpen W) (hWO : W ⊆ {p | p.1 ∈ O})
    (hgraph : ∀ z ∈ V, A (B z, q z) ∈ W → (A (B z, q z)).2 = g (A (B z, q z)).1) :
    ∃ χ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞,
      χ.source = V ∩ (fun z => A (B z, q z)) ⁻¹' W ∧
      (χ : E → F) = (fun z => (A (B z, q z)).1) ∧
      (χ.symm : F → E) = (fun x => B.symm (A.symm (x, g x)).1) := by
  let f : E → F := fun z => (A (B z, q z)).1
  let i : F → E := fun x => B.symm (A.symm (x, g x)).1
  let U := V ∩ (fun z => A (B z, q z)) ⁻¹' W
  have hU : IsOpen U :=
    hV.inter (hW.preimage (A.continuous.comp (B.continuous.prodMk hq.continuous)))
  have hleft : LeftInvOn i f U := by
    intro z hz
    have he : (f z, g (f z)) = A (B z, q z) :=
      Prod.ext rfl (hgraph z hz.1 hz.2).symm
    change B.symm (A.symm (f z, g (f z))).1 = z
    rw [he, A.symm_apply_apply, B.symm_apply_apply]
  have hf : ContDiff ℝ ∞ f :=
    (A.contDiff.comp (B.contDiff.prodMk hq)).fst
  have hi (z : E) (hz : z ∈ U) : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ i (f z) := by
    have hzO : f z ∈ O := hWO hz.2
    have hgAt := hg.contDiffAt (hO.mem_nhds hzO)
    exact (B.symm.contDiff.contDiffAt.comp _
      ((A.symm.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk hgAt)).fst)).contMDiffAt
  obtain ⟨χ, hsource, _, hfun, hinv⟩ :=
    hleft.exists_partialDiffeomorph hU hf.contMDiff.contMDiffOn hi
    (B.mfderivToContinuousLinearEquiv (by simp) (0 : E)).toLinearEquiv.finrank_eq
  exact ⟨χ, hsource, hfun, hinv⟩

theorem exists_isOpen_contDiffOn_graph_of_isCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
    {S K : Set (E × F)} (hK : IsCompact K) (hKS : K ⊆ S)
    (hinj : InjOn (Prod.fst : E × F → E) K)
    (hloc : ∀ p ∈ K, ∃ O : Set E, IsOpen O ∧ ∃ g : E → F, ContDiffOn ℝ n g O ∧
      ∃ W : Set (E × F), IsOpen W ∧ p ∈ W ∧ W ⊆ O ×ˢ univ ∧
        W ∩ S = W ∩ {q | q.2 = g q.1}) :
    ∃ O : Set E, IsOpen O ∧ ∃ g : E → F, ContDiffOn ℝ n g O ∧
      ∃ W : Set (E × F), IsOpen W ∧ K ⊆ W ∧ W ⊆ O ×ˢ univ ∧
        W ∩ S = W ∩ {q | q.2 = g q.1} := by
  classical
  let L : Set (E × F) := {p | ∃ O : Set E, IsOpen O ∧ ∃ g : E → F, ContDiffOn ℝ n g O ∧
    ∃ W : Set (E × F), IsOpen W ∧ p ∈ W ∧ W ⊆ O ×ˢ univ ∧
      W ∩ S = W ∩ {q | q.2 = g q.1}}
  have hL : IsOpen L := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨O, hO, g, hg, W, hW, hpW, hWO, hWeq⟩ := hp
    apply mem_of_superset (hW.mem_nhds hpW)
    intro q hq
    exact ⟨O, hO, g, hg, W, hW, hq, hWO, hWeq⟩
  let Ksub : Set S := Subtype.val ⁻¹' K
  have hKsub : IsCompact Ksub :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK
      (by simpa only [Subtype.range_coe] using hKS)
  have hsubinj : InjOn (fun p : S => p.val.1) Ksub := by
    intro p hp q hq heq
    exact Subtype.ext (hinj hp hq heq)
  have hsublocal (p : S) (hp : p ∈ Ksub) :
      ∃ V ∈ 𝓝 p, InjOn (fun q : S => q.val.1) V := by
    obtain ⟨O, _, g, _, W, hW, hpW, _, hWeq⟩ := hloc p.val hp
    refine ⟨Subtype.val ⁻¹' W, (hW.preimage continuous_subtype_val).mem_nhds hpW, ?_⟩
    intro q hq z hz heq
    change q.val.1 = z.val.1 at heq
    apply Subtype.ext
    apply Prod.ext heq
    have hqg := (hWeq.subset ⟨hq, q.property⟩).2
    have hzg := (hWeq.subset ⟨hz, z.property⟩).2
    change q.val.2 = g q.val.1 at hqg
    change z.val.2 = g z.val.1 at hzg
    rw [hqg, hzg, heq]
  obtain ⟨V, hV, hKV, hVinj⟩ := hsubinj.exists_isOpen_superset hKsub
    (fun _ _ => continuous_subtype_val.fst.continuousAt) hsublocal
  obtain ⟨N₀, hN₀, hN₀V⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hV
  let N : Set (E × F) := N₀ ∩ L
  have hN : IsOpen N := hN₀.inter hL
  have hKN : K ⊆ N := by
    intro p hp
    have hpV := hKV (show (⟨p, hKS hp⟩ : S) ∈ Ksub from hp)
    refine ⟨?_, hloc p hp⟩
    change (⟨p, hKS hp⟩ : S) ∈ Subtype.val ⁻¹' N₀
    rwa [hN₀V]
  have hNinj : InjOn (Prod.fst : E × F → E) (N ∩ S) := by
    intro p hp q hq heq
    have hpV : (⟨p, hp.2⟩ : S) ∈ V := by rw [← hN₀V]; exact hp.1.1
    have hqV : (⟨q, hq.2⟩ : S) ∈ V := by rw [← hN₀V]; exact hq.1.1
    exact congrArg Subtype.val (hVinj hpV hqV heq)
  have hlocal (p : E × F) (hp : p ∈ N ∩ S) :
      ∃ g : E → F, ContDiffAt ℝ n g p.1 ∧ g p.1 = p.2 ∧
        ∀ᶠ x in 𝓝 p.1, (x, g x) ∈ N ∩ S := by
    obtain ⟨O, hO, g, hg, W, hW, hpW, hWO, hWeq⟩ := hp.1.2
    have hpO : p.1 ∈ O := (hWO hpW).1
    have hgp : g p.1 = p.2 := (hWeq.subset ⟨hpW, hp.2⟩).2.symm
    have hgat : ContDiffAt ℝ n g p.1 := hg.contDiffAt (hO.mem_nhds hpO)
    have hcont : ContinuousAt (fun x => (x, g x)) p.1 := continuousAt_id.prodMk hgat.continuousAt
    have hmemN : ∀ᶠ x in 𝓝 p.1, (x, g x) ∈ N :=
      hcont (hN.mem_nhds (by simpa only [hgp, Prod.eta] using hp.1))
    have hmemW : ∀ᶠ x in 𝓝 p.1, (x, g x) ∈ W :=
      hcont (hW.mem_nhds (by simpa only [hgp, Prod.eta] using hpW))
    refine ⟨g, hgat, hgp, ?_⟩
    filter_upwards [hmemN, hmemW] with x hxN hxW
    exact ⟨hxN, (hWeq.symm.subset ⟨hxW, rfl⟩).2⟩
  let O : Set E := {x | ∃ y : F, (x, y) ∈ N ∩ S}
  let g : E → F := fun x => if hx : x ∈ O then Classical.choose hx else 0
  have hspec (x : E) (hx : x ∈ O) : (x, g x) ∈ N ∩ S := by
    dsimp only [g]
    rw [dite_eq_left hx]
    exact Classical.choose_spec hx
  have huniq (x : E) (hx : x ∈ O) (y : F) (hy : (x, y) ∈ N ∩ S) : y = g x :=
    congrArg Prod.snd (hNinj hy (hspec x hx) rfl)
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨f, _, _, hf⟩ := hlocal (x, g x) (hspec x hx)
    exact mem_of_superset hf (fun y hy => ⟨f y, hy⟩)
  have hg : ContDiffOn ℝ n g O := by
    intro x hx
    obtain ⟨f, hf, _, hfmem⟩ := hlocal (x, g x) (hspec x hx)
    have heq : g =ᶠ[𝓝 x] f := by
      filter_upwards [hfmem] with y hy
      exact (huniq y ⟨f y, hy⟩ (f y) hy).symm
    exact (hf.congr_of_eventuallyEq heq).contDiffWithinAt
  have hgraph : N ∩ S = {p : E × F | p.1 ∈ O ∧ p.2 = g p.1} := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨p.2, hp⟩, huniq p.1 ⟨p.2, hp⟩ p.2 hp⟩
    · rintro ⟨hp, heq⟩
      have h := hspec p.1 hp
      simpa only [← heq, Prod.eta] using h
  let W : Set (E × F) := N ∩ (O ×ˢ univ)
  refine ⟨O, hO, g, hg, W, hN.inter (hO.prod isOpen_univ), ?_, inter_subset_right, ?_⟩
  · intro p hp
    exact ⟨hKN hp, ⟨p.2, hKN hp, hKS hp⟩, mem_univ _⟩
  · ext p
    constructor
    · rintro ⟨hpW, hpS⟩
      exact ⟨hpW, (hgraph.subset ⟨hpW.1, hpS⟩).2⟩
    · rintro ⟨hpW, hpg⟩
      exact ⟨hpW, (hgraph.symm.subset ⟨hpW.2.1, hpg⟩).2⟩


end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Embedding/GraphChartNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/NormalForm/SaddleCapDerivative.lean ======
section


open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Morse

theorem fderiv_norm_sq_saddleBandLevelCurve_neg
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {s τ σ k r u : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r) (hu : u ∈ Ioo (-k) k)
    (hcurve : ∀ v ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ v) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (huV : saddleBandLevelCurve s τ σ u ∈ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r) :
    fderiv ℝ
      (fun p : ℝ × ℝ => ‖G.symm (B (saddleBandLevelCurve s p.1 σ p.2))‖ ^ 2)
      (τ, u) (1, 0) < 0 := by
  obtain ⟨χ, hχsource, hχfun, _⟩ := exists_partialDiffeomorph_saddleBandLevelCurve hs hσ
  have huone : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.trans hk⟩
  have hχu : (τ, u) ∈ χ.source := by rw [hχsource]; exact ⟨hτ, huone⟩
  let ψ := χ.trans (B.trans G.symm).toPartialDiffeomorph
  have hψsource : (τ, u) ∈ ψ.source := ⟨hχu, mem_univ _⟩
  have hψfun : (ψ : (ℝ × ℝ) → F) =
      fun p => G.symm (B (saddleBandLevelCurve s p.1 σ p.2)) := by
    change (fun p => G.symm (B (χ p))) = _
    rw [hχfun]
  have hface : ∀ᶠ v in 𝓝 u, ‖ψ (τ, v)‖ = r := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    obtain ⟨y, hy, hyeq⟩ := hcurve v hv
    rw [hψfun]
    change ‖G.symm (B (saddleBandLevelCurve s τ σ v))‖ = r
    rw [← hyeq, G.symm_apply_apply]
    simpa only [mem_sphere, dist_zero_right] using hy
  have hχcont := χ.toOpenPartialHomeomorph.continuousAt hχu
  change ContinuousAt χ (τ, u) at hχcont
  have hVpre : ∀ᶠ p in 𝓝 (τ, u), χ p ∈ V :=
    hχcont.eventually (hV.mem_nhds (by simpa only [hχfun] using huV))
  have hside' : ∀ᶠ p in 𝓝 (τ, u), τ ≤ p.1 → ‖ψ p‖ ≤ r := by
    filter_upwards [hVpre, χ.open_source.mem_nhds hχu] with p hpV hpχ hτp
    have hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1 := hχsource ▸ hpχ
    have hheight := saddleBandLevelCurve_height hs hp.1 hσ hp.2 (0 : ℝ)
    have hpball : B (χ p) ∈ G '' closedBall 0 r := by
      apply hside (χ p) hpV
      rw [hχfun]
      change s + τ ≤ (1 - (saddleBandLevelCurve s p.1 σ p.2).1 ^ 2) *
        ((saddleBandLevelCurve s p.1 σ p.2).2 ^ 2 + 2 * s) / 2
      linarith
    obtain ⟨y, hy, hyeq⟩ := hpball
    change ‖G.symm (B (χ p))‖ ≤ r
    rw [← hyeq, G.symm_apply_apply]
    exact mem_closedBall_zero_iff.mp hy
  have hψd := ((ψ.contMDiffOn.contDiffOn.contDiffAt
    (ψ.open_source.mem_nhds hψsource)).differentiableAt (by simp)).hasFDerivAt
  have hψsurj := (Analysis.bijective_fderiv_of_partialDiffeomorph ψ hψsource).surjective
  have hf := Analysis.fderiv_norm_sq_apply_neg_of_eventually_mem_closedBall
    hψd hψsurj hr (d := 0)
    (by simpa only [mem_sphere, dist_zero_right] using hface)
    (by simpa only [mem_closedBall, dist_zero_right] using hside')
  simpa only [sub_zero, hψfun] using hf

theorem exists_neg_fderiv_norm_sq_eq_smul_fderiv_saddle_height
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {s τ σ k r u : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r) (hu : u ∈ Ioo (-k) k)
    (hcurve : ∀ v ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ v) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (huV : saddleBandLevelCurve s τ σ u ∈ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r) :
    let p := B (saddleBandLevelCurve s τ σ u)
    ∃ a : ℝ, a < 0 ∧
      fderiv ℝ (fun x => ‖G.symm x‖ ^ 2) p =
        a • fderiv ℝ (fun x =>
          (1 - (B.symm x).1 ^ 2) * ((B.symm x).2 ^ 2 + 2 * s) / 2) p := by
  let p := B (saddleBandLevelCurve s τ σ u)
  let H : F → ℝ := fun x => ‖G.symm x‖ ^ 2
  let q : F → ℝ := fun x =>
    (1 - (B.symm x).1 ^ 2) * ((B.symm x).2 ^ 2 + 2 * s) / 2
  obtain ⟨χ, hχsource, hχfun, _⟩ := exists_partialDiffeomorph_saddleBandLevelCurve hs hσ
  have huone : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.trans hk⟩
  have hχu : (τ, u) ∈ χ.source := by rw [hχsource]; exact ⟨hτ, huone⟩
  let ψ := χ.trans B.toPartialDiffeomorph
  have hψsource : (τ, u) ∈ ψ.source := ⟨hχu, mem_univ _⟩
  have hψfun : (ψ : (ℝ × ℝ) → F) =
      fun z => B (saddleBandLevelCurve s z.1 σ z.2) := by
    change (fun z => B (χ z)) = _
    rw [hχfun]
  have hψp : ψ (τ, u) = p := congrFun hψfun (τ, u)
  have hψd := ((ψ.contMDiffOn.contDiffOn.contDiffAt
    (ψ.open_source.mem_nhds hψsource)).differentiableAt (by simp)).hasFDerivAt
  have hHd : HasFDerivAt H (fderiv ℝ H p) p :=
    ((G.symm.contDiff.differentiable (by simp) p).hasFDerivAt.norm_sq).differentiableAt.hasFDerivAt
  have hqd : HasFDerivAt q (fderiv ℝ q p) p := by
    have hq : ContDiff ℝ ∞ q := by
      exact ((contDiff_const.sub (B.symm.contDiff.fst.pow 2)).mul
        ((B.symm.contDiff.snd.pow 2).add contDiff_const)).div_const 2
    exact (hq.differentiable (by simp) p).hasFDerivAt
  let L := (fderiv ℝ H p).comp (fderiv ℝ ψ (τ, u))
  have hHp : HasFDerivAt H (fderiv ℝ H p) (ψ (τ, u)) := by rwa [hψp]
  have hqp : HasFDerivAt q (fderiv ℝ q p) (ψ (τ, u)) := by rwa [hψp]
  have hLd : HasFDerivAt (H ∘ ψ) L (τ, u) := hHp.comp (τ, u) hψd
  have hface : (fun v => (H ∘ ψ) (τ, v)) =ᶠ[𝓝 u] fun _ => r ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    obtain ⟨y, hy, hyeq⟩ := hcurve v hv
    change ‖G.symm (ψ (τ, v))‖ ^ 2 = r ^ 2
    rw [hψfun]
    change ‖G.symm (B (saddleBandLevelCurve s τ σ v))‖ ^ 2 = r ^ 2
    rw [← hyeq, G.symm_apply_apply]
    congr 1
    simpa only [mem_sphere, dist_zero_right] using hy
  have hin : HasFDerivAt (fun v : ℝ => (τ, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) u :=
    (hasFDerivAt_const τ u).prodMk (hasFDerivAt_id u)
  have hzero (v : ℝ) : L (0, v) = 0 :=
    congrArg (fun A : ℝ →L[ℝ] ℝ => A v)
      (((hLd.comp u hin).congr_of_eventuallyEq hface.symm).unique
        (hasFDerivAt_const (𝕜 := ℝ) (r ^ 2) u))
  have hneg : L (1, 0) < 0 := by
    rw [← hLd.fderiv]
    simpa only [H, Function.comp_def, hψfun] using
      fderiv_norm_sq_saddleBandLevelCurve_neg B G hs hτ hσ hk hr hu hcurve hV huV hside
  have hqeq : q ∘ ψ =ᶠ[𝓝 (τ, u)] fun z => s + z.1 := by
    filter_upwards [χ.open_source.mem_nhds hχu] with z hz
    have hz' : z ∈ Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1 := hχsource ▸ hz
    change (1 - (B.symm (ψ z)).1 ^ 2) * ((B.symm (ψ z)).2 ^ 2 + 2 * s) / 2 = s + z.1
    rw [hψfun]
    simp only [B.symm_apply_apply]
    simpa only [zero_add] using saddleBandLevelCurve_height hs hz'.1 hσ hz'.2 (0 : ℝ)
  have hqder : (fderiv ℝ q p).comp (fderiv ℝ ψ (τ, u)) =
      ContinuousLinearMap.fst ℝ ℝ ℝ := by
    exact (((hqp.comp (τ, u) hψd).congr_of_eventuallyEq hqeq.symm).unique
      (hasFDerivAt_fst.const_add s))
  refine ⟨L (1, 0), hneg, ?_⟩
  change fderiv ℝ H p = L (1, 0) • fderiv ℝ q p
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := (Analysis.bijective_fderiv_of_partialDiffeomorph ψ hψsource).surjective v
  have hqw := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A w) hqder
  change (fderiv ℝ q p) ((fderiv ℝ ψ (τ, u)) w) = w.1 at hqw
  change L w = L (1, 0) * (fderiv ℝ q p) ((fderiv ℝ ψ (τ, u)) w)
  rw [hqw]
  have hw : w = w.1 • (1, (0 : ℝ)) + (0, w.2) := by ext <;> simp
  calc
    L w = L (w.1 • (1, (0 : ℝ)) + (0, w.2)) := congrArg L hw
    _ = L (1, 0) * w.1 := by rw [map_add, map_smul, hzero]; simp [mul_comm]

theorem fderiv_saddle_height_radial_neg
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {s τ σ k r u : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r) (hu : u ∈ Ioo (-k) k)
    (hcurve : ∀ v ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ v) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (huV : saddleBandLevelCurve s τ σ u ∈ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r) :
    let p := B (saddleBandLevelCurve s τ σ u)
    fderiv ℝ (fun x =>
      (1 - (B.symm x).1 ^ 2) * ((B.symm x).2 ^ 2 + 2 * s) / 2) p
      (fderiv ℝ G (G.symm p) (G.symm p)) < 0 := by
  intro p
  let H : F → ℝ := fun x => ‖G.symm x‖ ^ 2
  let q : F → ℝ := fun x =>
    (1 - (B.symm x).1 ^ 2) * ((B.symm x).2 ^ 2 + 2 * s) / 2
  obtain ⟨α, hα, hαeq⟩ := exists_neg_fderiv_norm_sq_eq_smul_fderiv_saddle_height
    B G hs hτ hσ hk hr hu hcurve hV huV hside
  change fderiv ℝ H p = α • fderiv ℝ q p at hαeq
  have hcomp : H ∘ G = fun x : F => ‖x‖ ^ 2 := by
    funext x
    simp only [H, Function.comp_apply, G.symm_apply_apply]
  have hH : ContDiff ℝ ∞ H := G.symm.contDiff.norm_sq ℝ
  have hderiv : (fderiv ℝ H p).comp (fderiv ℝ G (G.symm p)) =
      fderiv ℝ (fun x : F => ‖x‖ ^ 2) (G.symm p) := by
    rw [← hcomp, fderiv_comp _ (hH.differentiable (by simp) _) (G.contDiff.differentiable (by simp) _),
      G.apply_symm_apply]
  have hnorm : ‖G.symm p‖ = r := by
    obtain ⟨x, hx, hxp⟩ := hcurve u hu
    change G x = p at hxp
    rw [← hxp, G.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp hx
  have hpos : 0 < fderiv ℝ H p (fderiv ℝ G (G.symm p) (G.symm p)) := by
    change 0 < ((fderiv ℝ H p).comp (fderiv ℝ G (G.symm p))) (G.symm p)
    rw [hderiv]
    have hd := (hasFDerivAt_id (𝕜 := ℝ) (G.symm p)).norm_sq
    simp only [id_eq] at hd
    rw [hd.fderiv]
    simpa [real_inner_self_eq_norm_sq, hnorm] using mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hr)
  rw [hαeq] at hpos
  change 0 < α * (fderiv ℝ q p (fderiv ℝ G (G.symm p) (G.symm p))) at hpos
  exact (mul_pos_iff.mp hpos).resolve_left (fun h => (not_lt_of_ge hα.le h.1)) |>.2

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/NormalForm/SaddleCapDerivative.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/NormalForm/SaddleGraphNeighborhood.lean ======
section


open Set Manifold Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.ODE (saddleBandCurve saddleBandCurve_zero saddleBandCurve_height)

namespace DifferentialGeometry.Topology.Morse

theorem image_inter_range_eq_saddle_band_time_change
    {E M : Type*} (B : (ℝ × ℝ) ≃ E) {T : E × ℝ → E × ℝ}
    (hT : Function.Injective T) {e : M → E × ℝ} {s ell : ℝ}
    {V W : Set (E × ℝ)}
    (hgraph : W ∩ range e = W ∩ {p |
      (1 - (B.symm p.1).1 ^ 2) * ((B.symm p.1).2 ^ 2 + 2 * s) / 2 =
        s + (p.2 - ell)})
    {ψ : ℝ × ℝ → ℝ}
    (hmodel : ∀ p ∈ V, T p =
      (B (saddleBandCurve (B.symm p.1) (ψ (p.2 - ell, (B.symm p.1).1))), p.2))
    (hregular : ∀ p ∈ V, ψ (p.2 - ell, (B.symm p.1).1) = 0 ∨
      (1 - (B.symm p.1).1 ^ 2 ≠ 0 ∧ (B.symm p.1).2 ≠ 0 ∧
        0 ≤ 1 + 2 * (1 - (B.symm p.1).1 ^ 2)⁻¹ *
          ψ (p.2 - ell, (B.symm p.1).1) / (B.symm p.1).2 ^ 2)) :
    T '' (V ∩ W) ∩ range (T ∘ e) = T '' (V ∩ W) ∩ {p |
      (1 - (B.symm p.1).1 ^ 2) * ((B.symm p.1).2 ^ 2 + 2 * s) / 2 =
        s + (p.2 - ell) + ψ (p.2 - ell, (B.symm p.1).1)} := by
  have hmodeliff (p : E × ℝ) (hp : p ∈ V) :
      (1 - (B.symm (T p).1).1 ^ 2) * ((B.symm (T p).1).2 ^ 2 + 2 * s) / 2 =
          s + ((T p).2 - ell) + ψ ((T p).2 - ell, (B.symm (T p).1).1) ↔
        (1 - (B.symm p.1).1 ^ 2) * ((B.symm p.1).2 ^ 2 + 2 * s) / 2 =
          s + (p.2 - ell) := by
    have henergy : (1 - (saddleBandCurve (B.symm p.1)
        (ψ (p.2 - ell, (B.symm p.1).1))).1 ^ 2) *
        ((saddleBandCurve (B.symm p.1) (ψ (p.2 - ell, (B.symm p.1).1))).2 ^ 2 +
          2 * s) / 2 =
        (1 - (B.symm p.1).1 ^ 2) * ((B.symm p.1).2 ^ 2 + 2 * s) / 2 +
          ψ (p.2 - ell, (B.symm p.1).1) := by
      rcases hregular p hp with hz | hr
      · rw [hz, saddleBandCurve_zero, add_zero]
      · simpa only [zero_add] using saddleBandCurve_height hr.1 hr.2.1 hr.2.2 0 s
    rw [hmodel p hp]
    simp only [Equiv.symm_apply_apply]
    change _ = s + (p.2 - ell) + ψ (p.2 - ell, (B.symm p.1).1) ↔ _
    rw [henergy]
    exact add_right_cancel_iff
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, m, hm⟩
    have hxrange : x ∈ range e := ⟨m, hT hm⟩
    have hxgraph := (hgraph.subset ⟨hx.2, hxrange⟩).2
    exact ⟨⟨x, hx, rfl⟩, (hmodeliff x hx.1).mpr hxgraph⟩
  · rintro ⟨⟨x, hx, rfl⟩, htarget⟩
    have hxgraph := (hmodeliff x hx.1).mp htarget
    obtain ⟨m, hm⟩ := (hgraph.symm.subset ⟨hx.2, hxgraph⟩).2
    exact ⟨⟨x, hx, rfl⟩, m, congrArg T hm⟩

theorem exists_cthickening_inter_range_comp_eq_saddle_band_time_change
    {E M : Type*} [PseudoMetricSpace E]
    (B : (ℝ × ℝ) ≃ E) (T : (E × ℝ) ≃ₜ (E × ℝ))
    {e : M → E × ℝ} {s ell : ℝ} {V W : Set (E × ℝ)}
    (hV : IsOpen V) (hW : IsOpen W)
    (hgraph : W ∩ range e = W ∩ {p |
      (1 - (B.symm p.1).1 ^ 2) * ((B.symm p.1).2 ^ 2 + 2 * s) / 2 =
        s + (p.2 - ell)})
    {ψ : ℝ × ℝ → ℝ}
    (hmodel : ∀ p ∈ V, T p =
      (B (saddleBandCurve (B.symm p.1) (ψ (p.2 - ell, (B.symm p.1).1))), p.2))
    (hregular : ∀ p ∈ V, ψ (p.2 - ell, (B.symm p.1).1) = 0 ∨
      (1 - (B.symm p.1).1 ^ 2 ≠ 0 ∧ (B.symm p.1).2 ≠ 0 ∧
        0 ≤ 1 + 2 * (1 - (B.symm p.1).1 ^ 2)⁻¹ *
          ψ (p.2 - ell, (B.symm p.1).1) / (B.symm p.1).2 ^ 2))
    {K : Set (E × ℝ)} (hK : IsCompact K) (hKV : K ⊆ V) (hKW : K ⊆ W) :
    ∃ Z : Set (E × ℝ), Z = T '' (V ∩ W) ∧ IsOpen Z ∧ Z ⊆ T '' V ∧
      T '' K ⊆ Z ∧
      Z ∩ range (T ∘ e) = Z ∩ {p |
        (1 - (B.symm p.1).1 ^ 2) * ((B.symm p.1).2 ^ 2 + 2 * s) / 2 =
          s + (p.2 - ell) + ψ (p.2 - ell, (B.symm p.1).1)} ∧
      ∃ ε > 0, cthickening ε (T '' K) ⊆ Z := by
  let Z := T '' (V ∩ W)
  have hZ : IsOpen Z := T.isOpenMap _ (hV.inter hW)
  have hKZ : T '' K ⊆ Z := image_mono (subset_inter hKV hKW)
  obtain ⟨ε, hε, hεZ⟩ := (hK.image T.continuous).exists_cthickening_subset_open hZ hKZ
  exact ⟨Z, rfl, hZ, image_mono inter_subset_left, hKZ,
    image_inter_range_eq_saddle_band_time_change B T.injective hgraph hmodel hregular,
    ε, hε, hεZ⟩

end DifferentialGeometry.Topology.Morse

theorem Manifold.IsSmoothEmbedding.exists_cthickening_inter_range_comp_eq_saddle_band_time_change
    {P H M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → (ℝ × ℝ) × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ e)
    (T : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
    {s ell : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ P)
    (hgraph : (fun z : ℝ × ℝ => (z, ell + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) '' U ⊆
      range e)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : IsOpen W)
    (hKW : (fun z : ℝ × ℝ => (z, ell + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) '' K ⊆ W)
    {ψ : ℝ × ℝ → ℝ}
    (hmodel : ∀ p ∈ W, T p = (saddleBandCurve p.1 (ψ (p.2 - ell, p.1.1)), p.2))
    (hregular : ∀ p ∈ W, ψ (p.2 - ell, p.1.1) = 0 ∨
      (1 - p.1.1 ^ 2 ≠ 0 ∧ p.1.2 ≠ 0 ∧
        0 ≤ 1 + 2 * (1 - p.1.1 ^ 2)⁻¹ * ψ (p.2 - ell, p.1.1) / p.1.2 ^ 2)) :
    ∃ V : Set ((ℝ × ℝ) × ℝ), IsOpen V ∧ V ⊆ T '' W ∧
      V ∩ range (T ∘ e) = V ∩ {p | (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 =
        s + (p.2 - ell) + ψ (p.2 - ell, p.1.1)} ∧
      ∃ ε > 0, cthickening ε
        (T '' ((fun z : ℝ × ℝ => (z, ell + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) '' K)) ⊆ V := by
  let q : ℝ × ℝ → ℝ := fun z => ell + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
  have hq : ContDiff ℝ ∞ q := by fun_prop
  obtain ⟨V₀, hV₀, hgraphV₀, _, hV₀eq⟩ :=
    he.exists_isOpen_inter_range_eq_graph hU hq.contDiffOn hdim hgraph
  have henergy : V₀ ∩ range e = V₀ ∩
      {p | (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 = s + (p.2 - ell)} := by
    rw [hV₀eq]
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    apply and_congr_right
    intro _
    dsimp only [q]
    constructor <;> intro h <;> linarith
  have hcompact : IsCompact ((fun z => (z, q z)) '' K) :=
    hK.image (continuous_id.prodMk hq.continuous)
  have hsubset : (fun z => (z, q z)) '' K ⊆ V₀ :=
    (image_mono hKU).trans hgraphV₀
  obtain ⟨V, _, hV, hVW, _, hVeq, ε, hε, hεV⟩ :=
    DifferentialGeometry.Topology.Morse.exists_cthickening_inter_range_comp_eq_saddle_band_time_change
      (Equiv.refl (ℝ × ℝ)) T hW hV₀ henergy hmodel hregular hcompact hKW hsubset
  exact ⟨V, hV, hVW, hVeq, ε, hε, hεV⟩
end
-- ====== end DifferentialGeometry/Topology/Morse/NormalForm/SaddleGraphNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/HeightReparametrization.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Diffeomorph

theorem exists_compact_isotopy_height_reparametrization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set (E × ℝ)} (hK : IsCompact K)
    {l u c d : ℝ} (hc : c ∈ Ioo l u) (hd : d ∈ Ioo l u) :
    ∃ φ : ℝ → ℝ ≃ₘ[ℝ] ℝ,
      ContDiff ℝ ∞ (fun z : ℝ × ℝ => φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × ℝ => (φ z.1).symm z.2) ∧
      φ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞ ∧ φ 1 c = d ∧
      (∀ t y, 0 < deriv (φ t) y) ∧
      (∀ t, EqOn (φ t) id (Ioo l u)ᶜ ∧ EqOn (φ t).symm id (Ioo l u)ᶜ) ∧
      ∃ V : Set (E × ℝ), IsOpen V ∧ K ⊆ V ∧
        ∃ H : ℝ → (E × ℝ) ≃ₘ[ℝ] (E × ℝ),
          ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => H z.1 z.2) ∧
          ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => (H z.1).symm z.2) ∧
          H 0 = Diffeomorph.refl 𝓘(ℝ, E × ℝ) (E × ℝ) ∞ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ V, H t z = (z.1, φ t z.2)) ∧
          (∀ t z, (H t z).1 = z.1) ∧
          (∀ t, EqOn (H t) id {z | z.2 ∉ Ioo l u} ∧
            EqOn (H t).symm id {z | z.2 ∉ Ioo l u}) ∧
          ∃ S : Set (E × ℝ), IsCompact S ∧ ∀ t,
            EqOn (H t) id Sᶜ ∧ EqOn (H t).symm id Sᶜ := by
  obtain ⟨φ, hφ, hφi, hφ0, hmove, _, J, hJ, hJU, hfix⟩ :=
    exists_isotopy_translation_in_open (isCompact_singleton (x := c)) isOpen_Ioo (d - c)
      (by
        intro t ht x hx
        have hx' : x = c := hx
        subst x
        change l < c + t * (d - c) ∧ c + t * (d - c) < u
        have hmem := (convex_Ioo l u) hc hd (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        have heq : (1 - t) • c + t • d = c + t * (d - c) := by simp only [smul_eq_mul]; ring
        rwa [heq] at hmem)
  have hφ1 : φ 1 c = d := by simpa using hmove 1 (by simp) c (mem_singleton c)
  have hder (t y : ℝ) : 0 < deriv (φ t) y := by
    have hp := (φ t).det_fderiv_pos_of_eqOn_compl_isCompact hJ (hfix t).1 y
    simpa only [LinearMap.det_ring, ContinuousLinearMap.coe_coe, fderiv_eq_smul_deriv,
      one_smul] using hp
  have hφfix (t : ℝ) : EqOn (φ t) id (Ioo l u)ᶜ ∧ EqOn (φ t).symm id (Ioo l u)ᶜ :=
    ⟨(hfix t).1.mono (compl_subset_compl.mpr hJU),
      (hfix t).2.mono (compl_subset_compl.mpr hJU)⟩
  let A (t : ℝ) : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
    { toEquiv := Equiv.prodCongr (Equiv.refl E) (φ t).toEquiv
      contMDiff_toFun := (contDiff_fst.prodMk ((φ t).contDiff.comp contDiff_snd)).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk ((φ t).symm.contDiff.comp contDiff_snd)).contMDiff }
  have hA : ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => A z.1 z.2) :=
    contDiff_snd.fst.prodMk (hφ.comp (contDiff_fst.prodMk contDiff_snd.snd))
  have hAi : ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => (A z.1).symm z.2) :=
    contDiff_snd.fst.prodMk (hφi.comp (contDiff_fst.prodMk contDiff_snd.snd))
  have hA0 (z : E × ℝ) : A 0 z = z := by
    change (z.1, φ 0 z.2) = z
    rw [hφ0]
    rfl
  obtain ⟨V, hV, hKV, H, hH, hHi, hH0, htrack, hfixed, hfirst, S, hS, _, hHfix⟩ :=
    exists_contDiff_compact_isotopy_eqOn_preserving_linear_map A hA hAi
      (ContinuousLinearMap.fst ℝ E ℝ) (fun _ _ => rfl)
      (A := {z : E × ℝ | z.2 ∉ Ioo l u}) (fun t z hz => Prod.ext rfl ((hφfix t).1 hz))
      (a := 0) (b := 1) hK isOpen_univ (fun _ _ _ _ => mem_univ _)
  refine ⟨φ, hφ, hφi, hφ0, hφ1, hder, hφfix, V, hV, hKV,
    H, hH, hHi, hH0, ?_, hfirst, hfixed, S, hS, hHfix⟩
  intro t ht z hz
  have h := htrack t ht z hz
  rwa [hA0] at h


theorem exists_eq_exponential_on_Iic
    {a b m μ : ℝ} (hab : a < b) (hbm : b < m) (hμ : 0 < μ) :
    ∃ ψ : ℝ ≃ₘ[ℝ] ℝ,
      (∀ t, 0 < deriv ψ t) ∧
      (∀ t ≤ a, ψ t = m - (m - a + 1) * Real.exp (-2 * μ * (t - b))) ∧
      ∀ t, b ≤ t → ψ t = t := by
  let C := m - a + 1
  have hC : 0 < C := by dsimp [C]; linarith
  let f : ℝ → ℝ := fun t => m - C * Real.exp (-2 * μ * (t - b))
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a))
  let g : ℝ → ℝ := fun t => f t + χ t * (t - f t)
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hχ : ContDiff ℝ ∞ χ := by dsimp [χ]; fun_prop
  have hg : ContDiff ℝ ∞ g := hf.add (hχ.mul (contDiff_id.sub hf))
  have hfd (t : ℝ) : HasDerivAt f (2 * μ * C * Real.exp (-2 * μ * (t - b))) t := by
    have hd := ((((hasDerivAt_id t).sub_const b).const_mul (-2 * μ)).exp.const_mul C).const_sub m
    convert hd using 1 <;> first | rfl | (dsimp; ring)
  have hfp (t : ℝ) : 0 < deriv f t := by
    rw [(hfd t).deriv]
    positivity
  have hχ01 (t : ℝ) : χ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχmono : Monotone χ := Real.smoothTransition.monotone.comp
    (fun x y hxy => div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_nonneg.mpr hab.le))
  have hχlo (t : ℝ) (ht : t ≤ a) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le))
  have hχhi (t : ℝ) (ht : b ≤ t) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
  have hglo (t : ℝ) (ht : t ≤ a) : g t = f t := by simp only [g, hχlo t ht, zero_mul, add_zero]
  have hghi (t : ℝ) (ht : b ≤ t) : g t = t := by dsimp only [g]; rw [hχhi t ht]; ring
  have hgap (t : ℝ) (ht : t ∈ Icc a b) : 0 < t - f t := by
    have he : 1 ≤ Real.exp (-2 * μ * (t - b)) := Real.one_le_exp_iff.mpr
      (by nlinarith [ht.2])
    have hm := mul_le_mul_of_nonneg_left he hC.le
    dsimp only [f]
    dsimp only [C] at hm
    nlinarith [ht.1]
  have hgd (t : ℝ) : deriv g t =
      (1 - χ t) * deriv f t + χ t + deriv χ t * (t - f t) := by
    have hd := (hf.differentiable (by simp) t).hasDerivAt.add
      ((hχ.differentiable (by simp) t).hasDerivAt.mul
        ((hasDerivAt_id t).sub (hf.differentiable (by simp) t).hasDerivAt))
    convert hd.deriv using 1 <;> first | rfl | (dsimp; ring)
  have hgp (t : ℝ) : 0 < deriv g t := by
    rw [hgd]
    have hweights := hχ01 t
    have hpositive : 0 < (1 - χ t) * deriv f t + χ t := by
      rcases eq_or_lt_of_le hweights.2 with heq | hlt
      · rw [heq]; norm_num
      · have hp := mul_pos (sub_pos.mpr hlt) (hfp t)
        linarith [hweights.1]
    have hterm : 0 ≤ deriv χ t * (t - f t) := by
      by_cases htlo : t ≤ a
      · have hmin : IsLocalMin χ t := Filter.Eventually.of_forall (fun x => by
          change χ t ≤ χ x
          rw [hχlo t htlo]
          exact (hχ01 x).1)
        rw [hmin.deriv_eq_zero, zero_mul]
      · by_cases hthi : b ≤ t
        · have hmax : IsLocalMax χ t := Filter.Eventually.of_forall (fun x => by
            change χ x ≤ χ t
            rw [hχhi t hthi]
            exact (hχ01 x).2)
          rw [hmax.deriv_eq_zero, zero_mul]
        · exact mul_nonneg hχmono.deriv_nonneg
            (hgap t ⟨(lt_of_not_ge htlo).le, (lt_of_not_ge hthi).le⟩).le
    linarith
  have hmono : StrictMono g := strictMono_of_deriv_pos hgp
  have hsurj : Function.Surjective g := by
    intro y
    let v := min (y - 1) (m - 1)
    have hvm : v < m := by dsimp [v]; linarith [min_le_right (y - 1) (m - 1)]
    have hvy : v < y := by dsimp [v]; linarith [min_le_left (y - 1) (m - 1)]
    let x := b - Real.log ((m - v) / C) / (2 * μ)
    have hratio : 0 < (m - v) / C := div_pos (sub_pos.mpr hvm) hC
    have hfx : f x = v := by
      have he : -2 * μ * (x - b) = Real.log ((m - v) / C) := by
        dsimp [x]
        field_simp
        ring
      dsimp only [f]
      rw [he, Real.exp_log hratio]
      field_simp
      ring
    let l := min a x
    let u := max b y
    have hlu : l ≤ u := (min_le_left a x).trans (hab.le.trans (le_max_left b y))
    have hlo : g l ≤ y := by
      rw [hglo l (min_le_left _ _)]
      exact ((strictMono_of_deriv_pos hfp).monotone (min_le_right a x)).trans
        (hfx.le.trans hvy.le)
    have hhi : y ≤ g u := by rw [hghi u (le_max_left _ _)]; exact le_max_right _ _
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hlu hg.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  have hlocal : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ g := by
    intro t
    let L := (ContinuousLinearEquiv.unitsEquivAut ℝ) (Units.mk0 (deriv g t) (hgp t).ne')
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv
      g hg.contMDiff t L (((hg.differentiable (by simp) t).hasDerivAt.hasFDerivAt_equiv
        (hgp t).ne').hasMFDerivAt)
  let ψ := hlocal.diffeomorphOfBijective ⟨hmono.injective, hsurj⟩
  have hψ : (ψ : ℝ → ℝ) = g := rfl
  exact ⟨ψ, hψ ▸ hgp, fun t ht => (congrFun hψ t).trans (hglo t ht),
    fun t ht => (congrFun hψ t).trans (hghi t ht)⟩


end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/HeightReparametrization.lean ======

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/QuadraticCapProjection.lean ======
section


open Set Metric
open scoped ContDiff Manifold
open DifferentialGeometry.Analysis.ODE

namespace Diffeomorph

private theorem cap_inverse_on_cylinder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D T : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (G : E ≃ₘ[ℝ] E)
    (H : ℝ → E ≃ₘ[ℝ] E) {b m : ℝ}
    (hD : ∀ t ≤ b, ∀ x, D (quadraticLevelScaling b m x t, t) = (H t x, t))
    (hT : ∀ z, T z = (G ((H z.2).symm z.1), z.2)) :
    ∀ t ≤ b, ∀ y, (D.trans T).symm (y, t) =
      (quadraticLevelScaling b m (G.symm y) t, t) := by
  intro t ht y
  apply (D.trans T).injective
  change (D.trans T) ((D.trans T).symm (y, t)) = (D.trans T) _
  rw [(D.trans T).apply_symm_apply]
  change (y, t) = T (D (quadraticLevelScaling b m (G.symm y) t, t))
  rw [hD t ht, hT]
  simp only [(H t).symm_apply_apply, G.apply_symm_apply]

theorem exists_exp_projection_quadratic_cylinder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D T : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (G : E ≃ₘ[ℝ] E)
    (H : ℝ → E ≃ₘ[ℝ] E) {a d b m r μ : ℝ}
    (had : a < d) (hdb : d ≤ b) (hbm : b < m) (hμ : 0 < μ)
    (hr : r ^ 2 = 2 * (m - b))
    (hDh : ∀ z, (D z).2 = z.2)
    (hD : ∀ t ≤ b, ∀ x, D (quadraticLevelScaling b m x t, t) = (H t x, t))
    (hT : ∀ z, T z = (G ((H z.2).symm z.1), z.2)) :
    ∃ (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ) (α : ℝ),
      0 < α ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, d ≤ t → ψ t = t) ∧
      (∀ p, (Q p).2 = ψ p.2) ∧
      (∀ t ≤ a, ∀ y, Q (y, t) = ((α * Real.exp (-μ * t)) • G.symm y, ψ t)) ∧
      (∀ p, d ≤ p.2 → Q p = (D.trans T).symm p) ∧
      Q '' ((G '' sphere 0 r) ×ˢ Iic b) ⊆
        {p : E × ℝ | p.2 = m - ‖p.1‖ ^ 2 / 2} ∧
      Q '' ((D.trans T) '' {p : E × ℝ | b ≤ p.2 ∧ p.2 = m - ‖p.1‖ ^ 2 / 2}) =
        {p : E × ℝ | b ≤ p.2 ∧ p.2 = m - ‖p.1‖ ^ 2 / 2} ∧
      ∀ t ≤ b, ∀ y, Q (y, t) =
        (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t) := by
  obtain ⟨ψ, hψd, hψlo, hψhi⟩ :=
    exists_eq_exponential_on_Iic
      had (hdb.trans_lt hbm) hμ
  let J : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
    { toEquiv := Equiv.prodCongr (Equiv.refl E) ψ.toEquiv
      contMDiff_toFun := (contDiff_fst.prodMk (ψ.contDiff.comp contDiff_snd)).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk (ψ.symm.contDiff.comp contDiff_snd)).contMDiff }
  let P := (D.trans T).symm
  let Q := J.trans P
  have hPh (p : E × ℝ) : (P p).2 = p.2 := by
    have he := (D.trans T).apply_symm_apply p
    have ht := congrArg Prod.snd he
    change (T (D (P p))).2 = p.2 at ht
    rw [hT, hDh] at ht
    exact ht
  have hQh (p : E × ℝ) : (Q p).2 = ψ p.2 := hPh (J p)
  have hfix (p : E × ℝ) (hp : d ≤ p.2) : Q p = P p := by
    change P (p.1, ψ p.2) = P p
    rw [hψhi p.2 hp]
  have hψb (t : ℝ) (ht : t ≤ b) : ψ t ≤ b := by
    have hle := (strictMono_of_deriv_pos hψd).monotone ht
    rwa [hψhi b hdb] at hle
  let α := Real.sqrt ((m - a + 1) / (m - b)) * Real.exp (μ * d)
  have hα : 0 < α := mul_pos (Real.sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr hbm)))
    (Real.exp_pos _)
  have hlow (t : ℝ) (ht : t ≤ a) (y : E) :
      Q (y, t) = ((α * Real.exp (-μ * t)) • G.symm y, ψ t) := by
    change P (y, ψ t) = _
    rw [cap_inverse_on_cylinder D T G H hD hT (ψ t) (hψb t (ht.trans (had.le.trans hdb)))]
    congr 1
    dsimp only [quadraticLevelScaling]
    congr 1
    have hrati : (ψ t - m) / (b - m) =
        (m - a + 1) / (m - b) * (Real.exp (μ * d) * Real.exp (-μ * t)) ^ 2 := by
      rw [hψlo t ht]
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      have he : -2 * μ * (t - d) = 2 * (μ * d + -μ * t) := by ring_nf
      rw [he]
      field_simp [sub_ne_zero.mpr hbm.ne, sub_ne_zero.mpr hbm.ne']
      ring_nf
    rw [hrati, Real.sqrt_mul (div_nonneg (by linarith) (sub_nonneg.mpr hbm.le)),
      Real.sqrt_sq (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    dsimp only [α]
    ring_nf
  refine ⟨Q, ψ, α, hα, hψd, hψhi, hQh, hlow, hfix, ?_, ?_, ?_⟩
  · rintro p ⟨⟨y, t⟩, ⟨⟨x, hx, rfl⟩, ht⟩, rfl⟩
    change (P (G x, ψ t)).2 = m - ‖(P (G x, ψ t)).1‖ ^ 2 / 2
    rw [cap_inverse_on_cylinder D T G H hD hT (ψ t) (hψb t ht), G.symm_apply_apply]
    have hnorm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have hs := norm_sq_quadraticLevelScaling b m x (t := ψ t)
      (div_nonneg_of_nonpos (by linarith [hψb t ht] : ψ t - m ≤ 0) (sub_neg.mpr hbm).le)
    rw [hnorm, hr] at hs
    have hsq : ‖quadraticLevelScaling b m x (ψ t)‖ ^ 2 = 2 * (m - ψ t) := by
      rw [hs]
      field_simp [sub_ne_zero.mpr hbm.ne]
      ring_nf
    change ψ t = m - ‖quadraticLevelScaling b m x (ψ t)‖ ^ 2 / 2
    rw [hsq]
    ring_nf
  · have hpoint (p : E × ℝ) (hp : b ≤ p.2) : Q ((D.trans T) p) = p := by
      rw [hfix _ (by change d ≤ (T (D p)).2; rw [hT, hDh]; exact hdb.trans hp)]
      exact (D.trans T).symm_apply_apply p
    ext p
    constructor
    · rintro ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hpoint z hz.1]
    · intro hp
      exact ⟨(D.trans T) p, mem_image_of_mem _ hp, hpoint p hp.1⟩
  · intro t ht y
    exact cap_inverse_on_cylinder D T G H hD hT (ψ t) (hψb t ht) y


private theorem quadraticLevelScaling_image_sphere_eq_height_level
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b m r t : ℝ} (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (ht : t ≤ b) :
    (fun x : E => quadraticLevelScaling b m x t) '' sphere 0 r =
      {x : E | t = m - ‖x‖ ^ 2 / 2} := by
  have hratio : 0 < (t - m) / (b - m) :=
    div_pos_of_neg_of_neg (sub_neg.mpr (ht.trans_lt hbm)) (sub_neg.mpr hbm)
  rw [quadraticLevelScaling_image_sphere b m hratio r]
  have hsquare : (Real.sqrt ((t - m) / (b - m)) * r) ^ 2 = 2 * (m - t) := by
    rw [mul_pow, Real.sq_sqrt hratio.le, hrsq]
    field_simp [sub_ne_zero.mpr hbm.ne]
    ring
  ext x
  simp only [mem_sphere_zero_iff_norm, mem_ofPred_eq]
  constructor
  · intro hx
    rw [← hx] at hsquare
    linarith
  · intro hx
    apply (sq_eq_sq₀ (norm_nonneg x) (mul_nonneg (Real.sqrt_nonneg _) hr)).mp
    rw [hsquare]
    linarith

theorem image_reference_cylinder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E × ℝ → E × ℝ) (G : E ≃ E) (ψ : ℝ ≃ ℝ)
    {b m r j : ℝ} (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQ : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t)) :
    Q '' ((G '' sphere 0 r) ×ˢ Icc j b) =
      {p : E × ℝ | ψ j ≤ p.2 ∧ p.2 ≤ b ∧ p.2 = m - ‖p.1‖ ^ 2 / 2} := by
  ext p
  constructor
  · rintro ⟨⟨y, t⟩, ⟨⟨x, hx, rfl⟩, ht⟩, rfl⟩
    have hψtb : ψ t ≤ b := by simpa only [hψb] using hψ.monotone ht.2
    rw [hQ t ht.2, G.symm_apply_apply]
    refine ⟨hψ.monotone ht.1, hψtb, ?_⟩
    exact (quadraticLevelScaling_image_sphere_eq_height_level hbm hr hrsq hψtb).subset
      (mem_image_of_mem _ hx)
  · rintro ⟨hpj, hpb, hplevel⟩
    have ht : ψ.symm p.2 ∈ Icc j b := by
      constructor
      · exact hψ.le_iff_le.mp (by simpa only [ψ.apply_symm_apply] using hpj)
      · exact hψ.le_iff_le.mp (by simpa only [ψ.apply_symm_apply, hψb] using hpb)
    obtain ⟨x, hx, hxscale⟩ :=
      (quadraticLevelScaling_image_sphere_eq_height_level hbm hr hrsq hpb).symm.subset hplevel
    change quadraticLevelScaling b m x p.2 = p.1 at hxscale
    refine ⟨(G x, ψ.symm p.2), ⟨mem_image_of_mem _ hx, ht⟩, ?_⟩
    rw [hQ _ ht.2, G.symm_apply_apply, ψ.apply_symm_apply, hxscale]

theorem image_reference_cylinder_union_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E × ℝ → E × ℝ) (G : E ≃ E) (ψ : ℝ ≃ ℝ)
    {b m r j : ℝ} (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hjb : j ≤ b) (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQ : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    {U : Set (E × ℝ)}
    (hcap : Q '' U = {p : E × ℝ | b ≤ p.2 ∧ p.2 = m - ‖p.1‖ ^ 2 / 2}) :
    Q '' (((G '' sphere 0 r) ×ˢ Icc j b) ∪ U) =
      {p : E × ℝ | ψ j ≤ p.2 ∧ p.2 = m - ‖p.1‖ ^ 2 / 2} := by
  have hψjb : ψ j ≤ b := by simpa only [hψb] using hψ.monotone hjb
  have hcylinder := image_reference_cylinder Q G ψ hbm hr hrsq hψ hψb hQ (j := j)
  rw [image_union, hcylinder, hcap]
  ext p
  constructor
  · rintro (⟨hpj, _, hplevel⟩ | ⟨hpb, hplevel⟩)
    · exact ⟨hpj, hplevel⟩
    · exact ⟨hψjb.trans hpb, hplevel⟩
  · rintro ⟨hpj, hplevel⟩
    rcases le_total p.2 b with hpb | hbp
    · exact Or.inl ⟨hpj, hpb, hplevel⟩
    · exact Or.inr ⟨hbp, hplevel⟩


theorem injOn_fst_of_exponential_formula
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₘ[ℝ] E) (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    (f : X → E) {α μ ℓ a : ℝ} (hα : α ≠ 0)
    (hQ : ∀ t ≤ ℓ + a, ∀ y, Q (y, t) = ((α * Real.exp (-μ * t)) • G.symm y, ψ t))
    {K : Set (X × ℝ)} (htime : ∀ p ∈ K, p.2 ≤ a)
    (hinj : InjOn (fun p : X × ℝ => Real.exp (-μ * p.2) • G.symm (f p.1)) K) :
    InjOn (fun p : X × ℝ => (Q (f p.1, ℓ + p.2)).1) K := by
  have hformula (p : X × ℝ) (hp : p ∈ K) :
      (Q (f p.1, ℓ + p.2)).1 =
        (α * Real.exp (-μ * ℓ)) • (Real.exp (-μ * p.2) • G.symm (f p.1)) := by
    rw [hQ (ℓ + p.2) (by linarith [htime p hp])]
    change (α * Real.exp (-μ * (ℓ + p.2))) • _ = _
    rw [show -μ * (ℓ + p.2) = -μ * ℓ + -μ * p.2 by ring,
      Real.exp_add, smul_smul, mul_assoc]
  intro p hp q hq heq
  apply hinj hp hq
  change (Q (f p.1, ℓ + p.2)).1 = (Q (f q.1, ℓ + q.2)).1 at heq
  rw [hformula p hp, hformula q hq] at heq
  exact smul_right_injective E (mul_ne_zero hα (Real.exp_ne_zero _)) heq


theorem exists_isOpen_graph_image_of_exponential_formula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₘ[ℝ] E) (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    {k μ ℓ a : ℝ} (hk : k ≠ 0)
    (hQ : ∀ q : E × ℝ, q.2 < a →
      Q q = (k • (Real.exp (-μ * (q.2 - ℓ)) • G.symm q.1), ψ q.2))
    {O : Set E} (hO : IsOpen O) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    {W : Set (E × ℝ)} (hW : IsOpen W) (hWO : W ⊆ {p | p.1 ∈ O})
    {Z S K : Set (E × ℝ)} (hZ : IsOpen Z)
    (hgraph : ∀ q ∈ Z, (Real.exp (-μ * (q.2 - ℓ)) • G.symm q.1, q.2 - ℓ) ∈ W →
      (q ∈ S ↔ q.2 - ℓ = g (Real.exp (-μ * (q.2 - ℓ)) • G.symm q.1)))
    (hKZ : K ⊆ Z) (hKa : ∀ q ∈ K, q.2 < a)
    (hKW : ∀ q ∈ K, (Real.exp (-μ * (q.2 - ℓ)) • G.symm q.1, q.2 - ℓ) ∈ W) :
    ∃ O' : Set E, IsOpen O' ∧ ∃ g' : E → ℝ, ContDiffOn ℝ ∞ g' O' ∧
      ∃ W' : Set (E × ℝ), IsOpen W' ∧ Q '' K ⊆ W' ∧ W' ⊆ Q '' Z ∧
        W' ⊆ {p | p.1 ∈ O'} ∧
        W' ∩ Q '' S = W' ∩ {p | p.2 = g' p.1} := by
  let P : E × ℝ → E × ℝ := fun q =>
    (Real.exp (-μ * (q.2 - ℓ)) • G.symm q.1, q.2 - ℓ)
  have hP : Continuous P := by dsimp [P]; fun_prop
  let V : Set (E × ℝ) := Z ∩ ({q : E × ℝ | q.2 < a} ∩ P ⁻¹' W)
  have hV : IsOpen V := hZ.inter ((isOpen_lt continuous_snd continuous_const).inter (hW.preimage hP))
  let O' : Set E := {x | k⁻¹ • x ∈ O}
  let g' : E → ℝ := fun x => ψ (ℓ + g (k⁻¹ • x))
  have hO' : IsOpen O' := hO.preimage (continuous_const.smul continuous_id)
  have hg' : ContDiffOn ℝ ∞ g' O' := ψ.contDiff.comp_contDiffOn
    (contDiffOn_const.add (hg.comp (contDiff_const.smul contDiff_id).contDiffOn (fun _ hx => hx)))
  refine ⟨O', hO', g', hg', Q '' V, Q.toHomeomorph.isOpenMap _ hV, ?_, ?_, ?_, ?_⟩
  · exact image_mono (fun q hq => ⟨hKZ hq, hKa q hq, hKW q hq⟩)
  · exact image_mono inter_subset_left
  · rintro _ ⟨q, hq, rfl⟩
    change k⁻¹ • (Q q).1 ∈ O
    rw [hQ q hq.2.1]
    simpa only [P, mem_ofPred_eq, inv_smul_smul₀ hk] using hWO hq.2.2
  · ext p
    constructor
    · rintro ⟨hp, hS⟩
      obtain ⟨q, hq, rfl⟩ := hp
      have hqS : q ∈ S := Q.injective.mem_set_image.mp hS
      have heq := (hgraph q hq.1 hq.2.2).mp hqS
      refine ⟨mem_image_of_mem Q hq, ?_⟩
      change (Q q).2 = ψ (ℓ + g (k⁻¹ • (Q q).1))
      rw [hQ q hq.2.1]
      simp only [inv_smul_smul₀ hk]
      rw [← heq, add_sub_cancel]
    · rintro ⟨hp, heq⟩
      obtain ⟨q, hq, rfl⟩ := hp
      refine ⟨mem_image_of_mem Q hq, mem_image_of_mem Q ?_⟩
      apply (hgraph q hq.1 hq.2.2).mpr
      change (Q q).2 = ψ (ℓ + g (k⁻¹ • (Q q).1)) at heq
      rw [hQ q hq.2.1] at heq
      simp only [inv_smul_smul₀ hk] at heq
      have he := ψ.injective heq
      linarith


private theorem quadraticLevelScaling_height_le_of_le_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b m r t : ℝ} (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (ht : t ≤ b) {x : E} (hx : r ≤ ‖x‖) :
    m - ‖quadraticLevelScaling b m x t‖ ^ 2 / 2 ≤ t := by
  have hratio : 0 ≤ (t - m) / (b - m) :=
    (div_pos_of_neg_of_neg (sub_neg.mpr (ht.trans_lt hbm)) (sub_neg.mpr hbm)).le
  have hsquare : r ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith only [mul_self_le_mul_self hr hx]
  have hle := mul_le_mul_of_nonneg_left hsquare hratio
  have heq : (t - m) / (b - m) * (2 * (m - b)) = 2 * (m - t) := by
    field_simp [sub_ne_zero.mpr hbm.ne]
    ring
  rw [hrsq, heq, ← norm_sq_quadraticLevelScaling b m x hratio] at hle
  linarith

theorem injOn_projection_union_quadratic_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E × ℝ → E × ℝ) (hQi : Function.Injective Q) (g : E → E)
    {ψ : ℝ → ℝ} {b m r j : ℝ}
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hjb : j ≤ b) (hψ : Monotone ψ) (hψb : ψ b = b)
    (hQ : ∀ t ≤ b, ∀ y, Q (y, t) = (quadraticLevelScaling b m (g y) (ψ t), ψ t))
    {K U : Set (E × ℝ)} (hK : ∀ q ∈ K, q.2 ≤ j ∧ r ≤ ‖g q.1‖)
    (hproj : InjOn (fun q => (Q q).1) K)
    (hcap : Q '' U ⊆ {p : E × ℝ | ψ j ≤ p.2 ∧ p.2 = m - ‖p.1‖ ^ 2 / 2}) :
    InjOn (fun q => (Q q).1) (K ∪ U) := by
  have hbound (q : E × ℝ) (hq : q ∈ K) :
      m - ‖(Q q).1‖ ^ 2 / 2 ≤ (Q q).2 ∧ (Q q).2 ≤ ψ j := by
    have hqt := (hK q hq).1.trans hjb
    have hψt : ψ q.2 ≤ b := by simpa only [hψb] using hψ hqt
    rcases q with ⟨y, t⟩
    rw [hQ t hqt y]
    exact ⟨quadraticLevelScaling_height_le_of_le_norm hbm hr hrsq hψt (hK (y, t) hq).2,
      hψ (hK (y, t) hq).1⟩
  have hupper (q : E × ℝ) (hq : q ∈ U) :
      ψ j ≤ (Q q).2 ∧ (Q q).2 = m - ‖(Q q).1‖ ^ 2 / 2 :=
    hcap (mem_image_of_mem Q hq)
  have hcross (q : E × ℝ) (hq : q ∈ K) (w : E × ℝ) (hw : w ∈ U)
      (heq : (Q q).1 = (Q w).1) : q = w := by
    obtain ⟨hqlo, hqhi⟩ := hbound q hq
    obtain ⟨hwlo, hweq⟩ := hupper w hw
    apply hQi
    apply Prod.ext heq
    rw [heq] at hqlo
    linarith
  intro q hq w hw heq
  change (Q q).1 = (Q w).1 at heq
  rcases hq with hq | hq <;> rcases hw with hw | hw
  · exact hproj hq hw heq
  · exact hcross q hq w hw heq
  · exact (hcross w hw q hq heq.symm).symm
  · apply hQi
    apply Prod.ext heq
    rw [(hupper q hq).2, (hupper w hw).2, heq]

theorem injOn_projection_union_quadratic_cap_of_disjoint_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E × ℝ → E × ℝ) (hQi : Function.Injective Q) (G : E ≃ₘ[ℝ] E)
    {ψ : ℝ → ℝ} {a b m r j : ℝ}
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hjb : j ≤ b) (hψ : Monotone ψ) (hψb : ψ b = b)
    (hQ : ∀ t ≤ b, ∀ y, Q (y, t) = (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    {K U : Set (E × ℝ)} (htime : ∀ q ∈ K, q.2 ∈ Icc a j)
    (hclear : Disjoint K (interior (G '' closedBall 0 r) ×ˢ Icc a j))
    (hproj : InjOn (fun q => (Q q).1) K)
    (hcap : Q '' U ⊆ {p : E × ℝ | ψ j ≤ p.2 ∧ p.2 = m - ‖p.1‖ ^ 2 / 2}) :
    InjOn (fun q => (Q q).1) (K ∪ U) := by
  apply injOn_projection_union_quadratic_cap Q hQi G.symm hbm hr hrsq hjb hψ hψb hQ _ hproj hcap
  intro q hq
  refine ⟨(htime q hq).2, ?_⟩
  by_contra hn
  have hinside : q.1 ∈ interior (G '' closedBall 0 r) := by
    apply interior_maximal (image_mono ball_subset_closedBall)
      (G.toHomeomorph.isOpenMap _ isOpen_ball)
    exact ⟨G.symm q.1, mem_ball_zero_iff.mpr (lt_of_not_ge hn), G.apply_symm_apply q.1⟩
  exact Set.disjoint_left.mp hclear hq ⟨hinside, htime q hq⟩

theorem symm_apply_fst_height_of_exponential_formula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₘ[ℝ] E) (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (ψ : ℝ → ℝ)
    {α μ a s t : ℝ}
    (hQ : ∀ v ≤ a, ∀ y, Q (y, v) = ((α * Real.exp (-μ * v)) • G.symm y, ψ v))
    (hs : s ≤ a) (ht : t ≤ a) (y : E) :
    Q.symm ((Q (y, s)).1, ψ t) = (G (Real.exp (μ * (t - s)) • G.symm y), t) := by
  apply Q.injective
  change Q (Q.symm ((Q (y, s)).1, ψ t)) = Q (G (Real.exp (μ * (t - s)) • G.symm y), t)
  rw [Q.apply_symm_apply, hQ t ht, G.symm_apply_apply, hQ s hs]
  refine Prod.ext ?_ rfl
  change (α * Real.exp (-μ * s)) • G.symm y =
    (α * Real.exp (-μ * t)) • (Real.exp (μ * (t - s)) • G.symm y)
  rw [smul_smul, mul_assoc, ← Real.exp_add,
    show -μ * t + μ * (t - s) = -μ * s by ring]

theorem disjoint_vertical_trace_of_quadratic_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (G : E ≃ₘ[ℝ] E) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    {a b m r : ℝ} (hbm : b < m) (hr : 0 < r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQheight : ∀ z, (Q z).2 = ψ z.2)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    (hQhi : ∀ z, b ≤ z.2 → Q z = P.symm z)
    {S : Set (E × ℝ)}
    (hlower : Disjoint S (interior (G '' closedBall 0 r) ×ˢ Icc a b))
    (hupper : Disjoint S (P '' {z : E × ℝ | b ≤ z.2 ∧ z.2 < m - ‖z.1‖ ^ 2 / 2})) :
    ∀ q : E × ℝ, (Q q).2 = m - ‖(Q q).1‖ ^ 2 / 2 →
      ∀ t ∈ Ico a q.2, Q.symm ((Q q).1, ψ t) ∉ S := by
  intro q hq t ht
  let w := Q.symm ((Q q).1, ψ t)
  have hQw : Q w = ((Q q).1, ψ t) := Q.apply_symm_apply _
  have hwtime : w.2 = t := hψ.injective
    ((hQheight w).symm.trans (congrArg Prod.snd hQw))
  have hbelow : ψ t < m - ‖(Q q).1‖ ^ 2 / 2 := by
    rw [← hq, hQheight]
    exact hψ ht.2
  by_cases htb : t ≤ b
  · have hψtb : ψ t ≤ b := by simpa only [hψb] using hψ.monotone htb
    have hscale : quadraticLevelScaling b m (G.symm w.1) (ψ t) = (Q q).1 := by
      have hw : w = (w.1, t) := Prod.ext rfl hwtime
      rw [hw, hQfull t htb] at hQw
      exact congrArg Prod.fst hQw
    have hnorm : ‖G.symm w.1‖ < r := by
      by_contra hn
      have hle := quadraticLevelScaling_height_le_of_le_norm hbm hr.le hrsq hψtb (le_of_not_gt hn)
      rw [hscale] at hle
      exact hbelow.not_ge hle
    intro hwS
    apply disjoint_left.mp hlower hwS
    refine ⟨?_, ?_, ?_⟩
    · change w.1 ∈ interior (G.toHomeomorph '' closedBall 0 r)
      rw [← G.toHomeomorph.image_interior, interior_closedBall (0 : E) hr.ne']
      exact ⟨G.symm w.1, mem_ball_zero_iff.mpr hnorm, G.apply_symm_apply w.1⟩
    · change a ≤ w.2
      rw [hwtime]
      exact ht.1
    · change w.2 ≤ b
      rw [hwtime]
      exact htb
  · have hbw : b ≤ w.2 := by rw [hwtime]; exact (lt_of_not_ge htb).le
    have hrepr : P ((Q q).1, ψ t) = w := by
      rw [← hQw, hQhi w hbw, P.apply_symm_apply]
    intro hwS
    apply disjoint_left.mp hupper hwS
    refine ⟨((Q q).1, ψ t), ⟨?_, hbelow⟩, hrepr⟩
    simpa only [hψb] using hψ.monotone (lt_of_not_ge htb).le

theorem image_projection_reference_cylinder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (G : E ≃ E) (ψ : ℝ ≃ ℝ)
    {a d b m r : ℝ} (hdb : d ≤ b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    (A : Set E) :
    (fun z : E × ℝ => (Q z).1) '' ((G '' sphere 0 r \ A) ×ˢ Ioo a d) =
      {y | ψ a < m - ‖y‖ ^ 2 / 2 ∧ m - ‖y‖ ^ 2 / 2 < ψ d ∧
        (Q.symm (y, m - ‖y‖ ^ 2 / 2)).1 ∉ A} := by
  have hψdb : ψ d ≤ b := by simpa only [hψb] using hψ.monotone hdb
  have himage := image_reference_cylinder Q G ψ hbm hr hrsq hψ hψb hQfull (j := a)
  have hQheight (z : E × ℝ) (hz : z.2 ≤ b) : (Q z).2 = ψ z.2 :=
    congrArg Prod.snd (hQfull z.2 hz z.1)
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hlevel : (Q z).2 = m - ‖(Q z).1‖ ^ 2 / 2 :=
      (himage.subset ⟨z, ⟨hz.1.1, hz.2.1.le, hz.2.2.le.trans hdb⟩, rfl⟩).2.2
    change ψ a < m - ‖(Q z).1‖ ^ 2 / 2 ∧ m - ‖(Q z).1‖ ^ 2 / 2 < ψ d ∧
      (Q.symm ((Q z).1, m - ‖(Q z).1‖ ^ 2 / 2)).1 ∉ A
    rw [← hlevel]
    refine ⟨?_, ?_, ?_⟩
    · rw [hQheight z (hz.2.2.le.trans hdb)]
      exact hψ hz.2.1
    · rw [hQheight z (hz.2.2.le.trans hdb)]
      exact hψ hz.2.2
    · simpa only [Prod.eta, Q.symm_apply_apply] using hz.1.2
  · intro hy
    obtain ⟨z, hz, hQz⟩ := himage.symm.subset
      (show (y, m - ‖y‖ ^ 2 / 2) ∈ {p : E × ℝ |
          ψ a ≤ p.2 ∧ p.2 ≤ b ∧ p.2 = m - ‖p.1‖ ^ 2 / 2}
        from ⟨hy.1.le, hy.2.1.le.trans hψdb, rfl⟩)
    have htime : ψ z.2 = m - ‖y‖ ^ 2 / 2 :=
      (hQheight z hz.2.2).symm.trans (congrArg Prod.snd hQz)
    have hzA : z.1 ∉ A := by
      have hsymm : Q.symm (y, m - ‖y‖ ^ 2 / 2) = z := by rw [← hQz, Q.symm_apply_apply]
      rw [← hsymm]
      exact hy.2.2
    have hzt : z.2 ∈ Ioo a d := by
      constructor
      · exact hψ.lt_iff_lt.mp (by rw [htime]; exact hy.1)
      · exact hψ.lt_iff_lt.mp (by rw [htime]; exact hy.2.1)
    exact ⟨z, ⟨⟨hz.1, hzA⟩, hzt⟩, congrArg Prod.fst hQz⟩

theorem isOpen_image_projection_reference_cylinder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (G : E ≃ E) (ψ : ℝ ≃ ℝ)
    {a d b m r : ℝ} (hdb : d ≤ b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    {A : Set E} (hA : IsClosed A) :
    IsOpen ((fun z : E × ℝ => (Q z).1) '' ((G '' sphere 0 r \ A) ×ˢ Ioo a d)) := by
  rw [image_projection_reference_cylinder Q G ψ hdb hbm hr hrsq hψ hψb hQfull A]
  have hq : Continuous (fun y : E => m - ‖y‖ ^ 2 / 2) := by fun_prop
  exact (isOpen_lt continuous_const hq).inter
    ((isOpen_lt hq continuous_const).inter
      (hA.isOpen_compl.preimage (Q.symm.continuous.comp (continuous_id.prodMk hq)).fst))

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/QuadraticCapProjection.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/NormalForm/SaddleCutoffProjection.lean ======
section


open Set Metric Filter Topology
open scoped ContDiff Manifold
open DifferentialGeometry.Analysis.ODE (saddleBandCurve saddleBandCurve_zero)

namespace DifferentialGeometry.Topology.Morse

private theorem fderiv_saddle_band_height_comp_neg
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {s τ σ k r v₀ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hcurve : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hκV : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {X : Set (ℝ × ℝ)}
    (hwidth : ∀ z ∈ X, z.1 ∈ Ioo (-k) k)
    (hbottom : ∀ z ∈ X, -v₀ ≤ σ * z.2) :
    ∀ x ∈ (B.trans G.symm) '' X,
      (1 - (B.symm (G x)).1 ^ 2) * ((B.symm (G x)).2 ^ 2 + 2 * s) / 2 - s - τ = 0 →
      fderiv ℝ (fun y =>
        (1 - (B.symm (G y)).1 ^ 2) * ((B.symm (G y)).2 ^ 2 + 2 * s) / 2 - s - τ) x x < 0 := by
  let Q : F → ℝ := fun x =>
    (1 - (B.symm x).1 ^ 2) * ((B.symm x).2 ^ 2 + 2 * s) / 2
  have hQ : ContDiff ℝ ∞ Q :=
    ((contDiff_const.sub (B.symm.contDiff.fst.pow 2)).mul
      ((B.symm.contDiff.snd.pow 2).add contDiff_const)).div_const 2
  intro x hx hzero
  obtain ⟨z, hz, rfl⟩ := hx
  have hzlevel : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + τ := by
    change Q (G (G.symm (B z))) - s - τ = 0 at hzero
    rw [G.apply_symm_apply] at hzero
    dsimp only [Q] at hzero
    rw [B.symm_apply_apply] at hzero
    linarith
  have hu := hwidth z hz
  have hzcurve := eq_saddleBandLevelCurve_of_height_eq_of_lower_bound hs hσ hv₀ hv₀τ
    (hbottom z hz) hzlevel
  have hrad := fderiv_saddle_height_radial_neg B G hs hτ hσ hk hr hu hcurve hV
    (hκV ⟨z.1, hu, rfl⟩) hside
  change fderiv ℝ Q (B (saddleBandLevelCurve s τ σ z.1))
    (fderiv ℝ G (G.symm (B (saddleBandLevelCurve s τ σ z.1)))
      (G.symm (B (saddleBandLevelCurve s τ σ z.1)))) < 0 at hrad
  rw [← hzcurve] at hrad
  change fderiv ℝ (fun x => Q (G x) - s - τ) (G.symm (B z)) (G.symm (B z)) < 0
  rw [fderiv_sub_const, fderiv_sub_const]
  have hchain := fderiv_comp (G.symm (B z)) (hQ.differentiable (by simp) _)
    (G.contDiff.differentiable (by simp) _)
  change fderiv ℝ (Q ∘ G) (G.symm (B z)) (G.symm (B z)) < 0
  rw [hchain, G.apply_symm_apply]
  exact hrad

theorem exists_injOn_exp_smul_saddle_band_cutoff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    {s τ σ k r v₀ a b : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hcurve : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hκV : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {X Y : Set (ℝ × ℝ)} (hX : IsCompact X) (hY : IsCompact Y)
    (hYX : Y ⊆ interior X)
    (hwidth : ∀ z ∈ X, z.1 ∈ Ioo (-k) k)
    (hbottom : ∀ z ∈ X, -v₀ ≤ σ * z.2) :
    let A : ℝ → ℝ := fun t =>
      (1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * (τ - t)
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      InjOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (-μ * p.2) • G.symm (B p.1))
        {p | p.1 ∈ Y ∧ p.2 ∈ Icc a b ∧
          (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - τ + κ p.1.1 * A p.2 = 0} := by
  intro A
  let C := B.trans G.symm
  let Q : F → ℝ := fun x =>
    (1 - (B.symm x).1 ^ 2) * ((B.symm x).2 ^ 2 + 2 * s) / 2
  let f : F → ℝ := fun x => Q (G x) - s - τ
  have hQ : ContDiff ℝ ∞ Q :=
    ((contDiff_const.sub (B.symm.contDiff.fst.pow 2)).mul
      ((B.symm.contDiff.snd.pow 2).add contDiff_const)).div_const 2
  have hf : ContDiff ℝ 1 f := ((hQ.comp G.contDiff).sub contDiff_const |>.sub contDiff_const).of_le (by simp)
  have hA : ContDiff ℝ 1 A := by
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using (Real.smoothTransition.contDiff_one_sub_mul_sub
      (τ / 4) (τ / 2) τ).of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  have hAn (t : ℝ) : deriv A t ≤ 0 := by
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using Real.smoothTransition.deriv_one_sub_mul_sub_nonpos
      (show τ / 4 < τ / 2 by linarith) (show τ / 2 ≤ τ by linarith) t
  have hAz (t : ℝ) (ht : deriv A t = 0) : A t = 0 := by
    have htlarge : τ / 2 ≤ t := by
      by_contra hn
      have heq : τ / 2 - τ / 4 = τ / 4 := by ring
      have hneg : deriv A t < 0 := by
        simpa only [heq] using Real.smoothTransition.deriv_one_sub_mul_sub_neg
          (show τ / 4 < τ / 2 by linarith) (show τ / 2 ≤ τ by linarith) (lt_of_not_ge hn)
      exact (ne_of_lt hneg) ht
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using Real.smoothTransition.one_sub_mul_sub_eq_zero
      (c := τ) (show τ / 4 < τ / 2 by linarith) htlarge
  let κG : F → ℝ := fun x => κ (B.symm (G x)).1
  have hκG : ContDiff ℝ 1 κG := hκ.comp ((B.symm.contDiff.comp G.contDiff).fst.of_le (by simp))
  have hinner : C '' Y ⊆ interior (C '' X) := by
    change C.toHomeomorph '' Y ⊆ interior (C.toHomeomorph '' X)
    rw [← C.toHomeomorph.image_interior]
    exact image_mono hYX
  obtain ⟨δ, hδ, hinj⟩ := DifferentialGeometry.Analysis.exists_injOn_exp_smul_add_mul_zero_set
    hf hκG hA (fun x => hκnonneg _) (hX.image C.continuous) (hY.image C.continuous) hinner
    (fun t _ => hAn t) (fun t _ => hAz t) (a := a) (b := b) (fderiv_saddle_band_height_comp_neg B G hs hτ hσ hk hr hv₀ hv₀τ
      hcurve hV hκV hside hwidth hbottom)
  refine ⟨δ, hδ, fun μ hμ p hp q hq heq => ?_⟩
  have hmap (p : (ℝ × ℝ) × ℝ) (hp : p.1 ∈ Y ∧ p.2 ∈ Icc a b ∧
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - τ + κ p.1.1 * A p.2 = 0) :
      (C p.1, p.2) ∈ {p : F × ℝ | p.1 ∈ C '' Y ∧ p.2 ∈ Icc a b ∧ f p.1 + κG p.1 * A p.2 = 0} := by
    refine ⟨mem_image_of_mem _ hp.1, hp.2.1, ?_⟩
    change Q (G (G.symm (B p.1))) - s - τ + κ (B.symm (G (G.symm (B p.1)))).1 * A p.2 = 0
    simpa only [Q, G.apply_symm_apply, B.symm_apply_apply] using hp.2.2
  have he := hinj μ hμ (hmap p hp) (hmap q hq) heq
  exact Prod.ext (C.injective (congrArg Prod.fst he)) (congrArg (fun z : F × ℝ => z.2) he)

theorem exists_injOn_exp_smul_saddle_band_cutoff_of_isCompact
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    {s τ σ k r v₀ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hcurve : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hκV : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hwidth : ∀ p ∈ K, p.1.1 ∈ Ioo (-k) k)
    (hbottom : ∀ p ∈ K, -v₀ < σ * p.1.2)
    (hmodel : ∀ p ∈ K,
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - τ +
        κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - τ / 4) / (τ / 4))) * (τ - p.2)) = 0) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      InjOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (-μ * p.2) • G.symm (B p.1)) K := by
  let Y : Set (ℝ × ℝ) := Prod.fst '' K
  have hY : IsCompact Y := hK.image continuous_fst
  let O : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo (-k) k ∧ -v₀ < σ * z.2}
  have hO : IsOpen O := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hYO : Y ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hwidth p hp, hbottom p hp⟩
  obtain ⟨ρ, hρ, hρO⟩ := hY.exists_cthickening_subset_open hO hYO
  have hinner : Y ⊆ interior (cthickening ρ Y) :=
    (self_subset_thickening hρ Y).trans (thickening_subset_interior_cthickening ρ Y)
  obtain ⟨R, _, hR⟩ := (hK.image continuous_snd).isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hinj⟩ := exists_injOn_exp_smul_saddle_band_cutoff
    B G hκ hκnonneg hs hτ hσ hk hr hv₀ hv₀τ hcurve hV hκV hside hY.cthickening hY hinner
    (fun z hz => (hρO hz).1) (fun z hz => (hρO hz).2.le) (a := -R) (b := R)
  refine ⟨δ, hδ, fun μ hμ => (hinj μ hμ).mono ?_⟩
  intro p hp
  refine ⟨mem_image_of_mem _ hp, ?_, hmodel p hp⟩
  simpa only [Real.norm_eq_abs, abs_le, mem_Icc] using hR p.2 (mem_image_of_mem _ hp)


private theorem isCompact_saddle_half_band
    {s h a j v₀ σ : ℝ} (hh1 : h < 1) :
    IsCompact {z : ℝ × ℝ | |z.1| ≤ h ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j} := by
  let K : Set (ℝ × (ℝ × ℝ)) := {p | p.1 ∈ Icc a j ∧ |p.2.1| ≤ h ∧
    (1 - p.2.1 ^ 2) * (p.2.2 ^ 2 + 2 * s) / 2 = s + p.1}
  have hK : IsCompact K := isCompact_saddle_band_graph_strip hh1
  have hclosed : IsClosed {p : ℝ × (ℝ × ℝ) | -v₀ ≤ σ * p.2.2} :=
    isClosed_le continuous_const (continuous_const.mul continuous_snd.snd)
  have heq : {z : ℝ × ℝ | |z.1| ≤ h ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j} =
      Prod.snd '' (K ∩ {p : ℝ × (ℝ × ℝ) | -v₀ ≤ σ * p.2.2}) := by
    ext z
    constructor
    · rintro ⟨hu, hv, ha, hj⟩
      exact ⟨((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s, z),
        ⟨⟨⟨ha, hj⟩, hu, by ring⟩, hv⟩, rfl⟩
    · rintro ⟨p, ⟨⟨ht, hu, heq⟩, hv⟩, rfl⟩
      exact ⟨hu, hv, by linarith [ht.1], by linarith [ht.2]⟩
  rw [heq]
  exact (hK.inter_right hclosed).image continuous_snd

private theorem zero_mem_interior_saddle_half_band
    {s h a j v₀ σ : ℝ} (hh : 0 < h) (ha : a < 0) (hj : 0 < j) (hv₀ : 0 < v₀) :
    (0, 0) ∈ interior {z : ℝ × ℝ | |z.1| ≤ h ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j} := by
  let O : Set (ℝ × ℝ) := {z | |z.1| < h ∧ -v₀ < σ * z.2 ∧
    a < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
    (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s < j}
  have hq : Continuous (fun z : ℝ × ℝ => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s) := by fun_prop
  have hO : IsOpen O :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
        ((isOpen_lt continuous_const hq).inter (isOpen_lt hq continuous_const)))
  apply mem_interior.mpr
  refine ⟨O, fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩, hO, ?_⟩
  dsimp only [O, mem_ofPred]
  norm_num
  exact ⟨hh, hv₀, ha, hj⟩

private theorem saddle_half_band_side_positive
    {s h a v₀ σ : ℝ} (hh : 0 ≤ h) (hh1 : h < 1) (hσ : σ ^ 2 = 1)
    (hlow : (1 - h ^ 2) * (v₀ ^ 2 + 2 * s) / 2 - s < a)
    {z : ℝ × ℝ} (hu : |z.1| = h) (hv : -v₀ ≤ σ * z.2)
    (ha : a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s) :
    0 < σ * z.2 := by
  by_contra hn
  have hvhi : σ * z.2 ≤ 0 := le_of_not_gt hn
  have hvsq : z.2 ^ 2 ≤ v₀ ^ 2 := by
    have hsquare : (σ * z.2) ^ 2 = z.2 ^ 2 := by rw [mul_pow, hσ, one_mul]
    nlinarith
  have husq : z.1 ^ 2 = h ^ 2 := by nlinarith [sq_abs z.1, congrArg (fun x : ℝ => x ^ 2) hu]
  have hden : 0 ≤ 1 - h ^ 2 := by nlinarith
  rw [husq] at ha
  have hm := mul_le_mul_of_nonneg_left hvsq hden
  nlinarith

private theorem saddleBandCurve_cutoff_eq_self_of_nonpos
    {s h t₀ a v₀ σ t : ℝ} (hs : 0 < s) (hh : 0 < h) (hσ : σ ^ 2 = 1)
    (hv₀t : v₀ ^ 2 / 2 < t₀ / 4) (hsmall : v₀ ^ 2 / 2 - a < s * h ^ 2 / 16)
    {θ : ℝ × ℝ → ℝ}
    (hθ0 : ∀ t u, t ≤ t₀ / 4 → |u| ≤ h / 4 → θ (t, u) = 0)
    {z : ℝ × ℝ} (hvlo : -v₀ ≤ σ * z.2) (hvhi : σ * z.2 ≤ 0)
    (hta : a ≤ t) (hlevel : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t) :
    saddleBandCurve z (θ (t, z.1) * (t₀ - t)) = z := by
  have hvsq : z.2 ^ 2 ≤ v₀ ^ 2 := by
    have hsquare : (σ * z.2) ^ 2 = z.2 ^ 2 := by rw [mul_pow, hσ, one_mul]
    nlinarith
  have hnonneg := mul_nonneg (sq_nonneg z.1) (sq_nonneg z.2)
  have ht : t ≤ v₀ ^ 2 / 2 := by nlinarith [mul_nonneg hs.le (sq_nonneg z.1)]
  have husmall : z.1 ^ 2 < h ^ 2 / 16 := by
    have hu : s * z.1 ^ 2 ≤ v₀ ^ 2 / 2 - a := by nlinarith
    nlinarith
  have hu : |z.1| ≤ h / 4 := by
    have hsqabs := sq_abs z.1
    nlinarith [abs_nonneg z.1]
  rw [hθ0 t z.1 (ht.trans hv₀t.le) hu, zero_mul, saddleBandCurve_zero]

private theorem saddleBandCurve_cutoff_lower_bound
    {s h t₀ a v₀ σ t : ℝ} (hs : 0 < s) (hh : 0 < h) (hσ : σ ^ 2 = 1)
    (hv₀ : 0 ≤ v₀) (hv₀t : v₀ ^ 2 / 2 < t₀ / 4)
    (hsmall : v₀ ^ 2 / 2 - a < s * h ^ 2 / 16)
    {θ : ℝ × ℝ → ℝ}
    (hθ0 : ∀ t u, t ≤ t₀ / 4 → |u| ≤ h / 4 → θ (t, u) = 0)
    {z : ℝ × ℝ} (hvlo : -v₀ ≤ σ * z.2) (hta : a ≤ t)
    (hlevel : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t) :
    -v₀ ≤ σ * (saddleBandCurve z (θ (t, z.1) * (t₀ - t))).2 := by
  by_cases hvhi : σ * z.2 ≤ 0
  · rw [saddleBandCurve_cutoff_eq_self_of_nonpos hs hh hσ hv₀t hsmall hθ0 hvlo hvhi hta hlevel]
    exact hvlo
  · have hpos : 0 ≤ σ * (saddleBandCurve z (θ (t, z.1) * (t₀ - t))).2 := by
      change 0 ≤ σ * (Real.sqrt _ * z.2)
      rw [mul_left_comm σ]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_of_not_ge hvhi)
    linarith

private theorem isCompact_image_saddle_half_band_and_cutoff_model
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F)
    (T : (F × ℝ) ≃ₘ[ℝ] (F × ℝ))
    {c s h k a j ε d t₀ v₀ σ : ℝ} (hs : 0 < s) (hh : 0 < h) (hh1 : h < 1)
    (hkh : k < h) (haε : -ε ≤ a) (hjd : j ≤ d)
    (hσ : σ ^ 2 = 1) (hv₀ : 0 < v₀)
    (hv₀t : v₀ ^ 2 / 2 < t₀ / 4) (hsmall : v₀ ^ 2 / 2 - a < s * h ^ 2 / 16)
    {θ : ℝ × ℝ → ℝ} {κ : ℝ → ℝ}
    (hθ0 : ∀ t u, t ≤ t₀ / 4 → |u| ≤ h / 4 → θ (t, u) = 0)
    (hθformula : ∀ t u, θ (t, u) =
      1 - (1 - Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4))) * κ u)
    {V : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hVreg : ∀ q ∈ V, θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
      (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
        0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ *
          (θ (q.1, q.2.1) * (t₀ - q.1)) / q.2.2 ^ 2))
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1)) :
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
      (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    IsCompact (J '' R) ∧
      (∀ p ∈ J '' R, p.1.1 ∈ Ioo (-h) h ∧ -v₀ ≤ σ * p.1.2 ∧
        p.2 ∈ Icc a j ∧
        (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - t₀ +
          κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - t₀ / 4) / (t₀ / 4))) *
            (t₀ - p.2)) = 0) := by
  intro R J
  let E : (ℝ × ℝ) → ℝ := fun z => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2
  have hJ : Continuous J := by
    exact (B.symm.continuous.comp
      ((T.continuous.comp (B.continuous.prodMk (by fun_prop))).fst)).prodMk (by fun_prop)
  have hcompact : IsCompact (J '' R) :=
    (isCompact_saddle_half_band (hkh.trans hh1)).image hJ
  have hpoints : ∀ p ∈ J '' R, p.1.1 ∈ Ioo (-h) h ∧ -v₀ ≤ σ * p.1.2 ∧
      p.2 ∈ Icc a j ∧
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - t₀ +
        κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - t₀ / 4) / (t₀ / 4))) *
          (t₀ - p.2)) = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have hzV : (E z - s, z) ∈ V := hKV
      ⟨⟨haε.trans hz.2.2.1, hz.2.2.2.trans hjd⟩, hz.1.trans hkh.le, by dsimp only [E]; ring⟩
    have hJz : J z = (saddleBandCurve z (θ (E z - s, z.1) * (t₀ - (E z - s))), E z - s) := by
      have heq := hTmodel (E z - s, z) hzV
      have hheight : c + s + (E z - s) = c + E z := by ring
      rw [hheight] at heq
      change (B.symm (T (B z, c + E z)).1, E z - s) = _
      rw [heq, B.symm_apply_apply]
    rw [hJz]
    have henergy : E (saddleBandCurve z (θ (E z - s, z.1) * (t₀ - (E z - s)))) =
        E z + θ (E z - s, z.1) * (t₀ - (E z - s)) := by
      rcases hVreg (E z - s, z) hzV with hzero | ⟨hu, hv, hrad⟩
      · rw [hzero, saddleBandCurve_zero, add_zero]
      · simpa only [zero_add, E] using
          DifferentialGeometry.Analysis.ODE.saddleBandCurve_height hu hv hrad.le (0 : ℝ) s
    refine ⟨?_, saddleBandCurve_cutoff_lower_bound hs hh hσ hv₀.le hv₀t hsmall hθ0
      hz.2.1 hz.2.2.1 (by dsimp only [E]; ring), ⟨hz.2.2.1, hz.2.2.2⟩, ?_⟩
    · change z.1 ∈ Ioo (-h) h
      obtain ⟨hl, hr⟩ := abs_le.mp hz.1
      exact ⟨by linarith, hr.trans_lt hkh⟩
    · change E (saddleBandCurve z (θ (E z - s, z.1) * (t₀ - (E z - s)))) - s - t₀ +
        κ z.1 * ((1 - Real.smoothTransition (((E z - s) - t₀ / 4) / (t₀ / 4))) *
          (t₀ - (E z - s))) = 0
      rw [henergy, hθformula]
      ring
  exact ⟨hcompact, hpoints⟩

private theorem exists_injOn_exp_smul_saddle_cutoff_union_wall
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F)
    (G : F ≃ₘ[ℝ] F)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    {s t₀ σ h r v₀ a b k : ℝ} (hs : 0 ≤ s) (ht₀ : 0 < t₀)
    (hσ : σ ^ 2 = 1) (hh1 : h < 1) (hkh : k < h) (hr : 0 < r)
    (hv₀ : 0 < v₀) (hv₀t : v₀ ^ 2 < 2 * t₀)
    (hκzero : ∀ u, h / 2 ≤ |u| → κ u = 0)
    (hcurve : ∀ u ∈ Ioo (-h) h,
      B (saddleBandLevelCurve s t₀ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hcurveV : saddleBandLevelCurve s t₀ σ '' Ioo (-h) h ⊆ V)
    (hside : ∀ z ∈ V, s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hwidth : ∀ p ∈ K, p.1.1 ∈ Ioo (-h) h)
    (hbottom : ∀ p ∈ K, -v₀ < σ * p.1.2)
    (hmodel : ∀ p ∈ K,
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - t₀ +
        κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - t₀ / 4) / (t₀ / 4))) * (t₀ - p.2)) = 0) :
    let C : Set ((ℝ × ℝ) × ℝ) :=
      (fun q : ℝ × ℝ => (saddleBandLevelCurve s t₀ σ q.1, q.2)) ''
        {q | |q.1| ≤ k ∧ h / 2 ≤ |q.1| ∧ q.2 ∈ Icc a b}
    IsCompact C ∧ ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      InjOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (-μ * p.2) • G.symm (B p.1)) (K ∪ C) := by
  intro C
  let P : Set (ℝ × ℝ) := {q | |q.1| ≤ k ∧ h / 2 ≤ |q.1| ∧ q.2 ∈ Icc a b}
  have hPcompact : IsCompact P := by
    have heq : P = (Icc (-k) k ×ˢ Icc a b) ∩ {q : ℝ × ℝ | h / 2 ≤ |q.1|} := by
      ext q
      simp only [P, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, abs_le]
      tauto
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const continuous_fst.abs)
  have hPwidth (q : ℝ × ℝ) (hq : q ∈ P) : q.1 ∈ Ioo (-h) h := by
    have hu := abs_le.mp hq.1
    exact ⟨by linarith [hu.1], hu.2.trans_lt hkh⟩
  have hPunit (q : ℝ × ℝ) (hq : q ∈ P) : q.1 ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [(hPwidth q hq).1], (hPwidth q hq).2.trans hh1⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ => (saddleBandLevelCurve s t₀ σ q.1, q.2)) P :=
    (((contDiffOn_saddleBandLevelCurve hs ht₀ σ).continuousOn.comp
      continuousOn_fst hPunit).prodMk continuousOn_snd)
  have hC : IsCompact C := hPcompact.image_of_continuousOn hcont
  refine ⟨hC, ?_⟩
  apply exists_injOn_exp_smul_saddle_band_cutoff_of_isCompact B G hκ hκnonneg hs ht₀
    hσ hh1 hr hv₀.le hv₀t hcurve hV hcurveV hside (hK.union hC)
  · intro p hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact hwidth p hp
    · exact hPwidth q hq
  · intro p hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact hbottom p hp
    · have hnonneg : 0 ≤ σ * (saddleBandLevelCurve s t₀ σ q.1).2 := by
        change 0 ≤ σ * (σ * Real.sqrt _)
        rw [← mul_assoc, ← pow_two, hσ, one_mul]
        exact Real.sqrt_nonneg _
      linarith
  · intro p hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact hmodel p hp
    · have hlevel := saddleBandLevelCurve_height hs ht₀ hσ (hPunit q hq) (0 : ℝ)
      have hzero : κ (saddleBandLevelCurve s t₀ σ q.1).1 = 0 := hκzero q.1 hq.2.1
      dsimp only [Prod.fst, Prod.snd]
      rw [hzero, zero_mul, add_zero]
      linarith


theorem exists_injOn_exp_smul_saddle_band_cutoff_on_half_band
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F)
    (G : F ≃ₘ[ℝ] F)
    (T : (F × ℝ) ≃ₘ[ℝ] (F × ℝ))
    {c s h ε t₀ d σ r : ℝ} (hs : 0 < s) (hh : 0 < h) (hh1 : h < 1)
    (hε : 0 < ε) (hεh : ε < s * h ^ 2 / 16) (ht₀ : 0 < t₀) (ht₀d : t₀ < d)
    (hσ : σ ^ 2 = 1) (hr : 0 < r)
    {θ : ℝ × ℝ → ℝ} (κ : ContDiffBump (0 : ℝ)) (hκout : κ.rOut = h / 2)
    (hθ0 : ∀ t u, t ≤ t₀ / 4 → |u| ≤ h / 4 → θ (t, u) = 0)
    (hθformula : ∀ t u, θ (t, u) =
      1 - (1 - Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4))) * κ u)
    {V : Set (ℝ × (ℝ × ℝ))} {U : Set (ℝ × ℝ)}
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hVreg : ∀ q ∈ V, θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
      (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
        0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ *
          (θ (q.1, q.2.1) * (t₀ - q.1)) / q.2.2 ^ 2))
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1))
    (hrawU : ∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → z ∈ U)
    (hTheight : ∀ q, (T q).2 = q.2)
    (hcurve : ∀ u ∈ Ioo (-h) h,
      B (saddleBandLevelCurve s t₀ σ u) ∈ G '' sphere 0 r)
    {Vside : Set (ℝ × ℝ)} (hVside : IsOpen Vside)
    (hcurveVside : saddleBandLevelCurve s t₀ σ '' Ioo (-h) h ⊆ Vside)
    (hside : ∀ z ∈ Vside, s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    (f : (ℝ × ℝ) → F × ℝ)
    (hgraph : ∀ z ∈ U, f z = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)) :
    ∃ v₀ > 0, v₀ ^ 2 / 2 < t₀ / 4 ∧
      ∀ j ∈ Ioo (t₀ / 2) t₀,
      let R : Set (ℝ × ℝ) := {z | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
        -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
      let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
        (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
      let C : Set ((ℝ × ℝ) × ℝ) :=
        (fun q : ℝ × ℝ => (saddleBandLevelCurve s t₀ σ q.1, q.2)) ''
          {q | |q.1| ≤ 7 * h / 8 ∧ h / 2 ≤ |q.1| ∧ q.2 ∈ Icc (-ε / 2) j}
      IsCompact R ∧ (0, 0) ∈ interior R ∧ R ⊆ U ∧
        IsCompact (J '' R) ∧ IsCompact C ∧
        (∀ z ∈ R, (B (J z).1, c + s + (J z).2) =
          T (f z)) ∧
        (∀ p ∈ J '' R, p.1.1 ∈ Ioo (-h) h ∧ -v₀ ≤ σ * p.1.2 ∧ p.2 ∈ Icc (-ε / 2) j ∧
          (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - t₀ +
            κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - t₀ / 4) / (t₀ / 4))) *
              (t₀ - p.2)) = 0) ∧
        (∀ z ∈ R, |z.1| = 5 * h / 8 → 0 < σ * z.2) ∧
        ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
          InjOn (fun z => Real.exp (-μ * (J z).2) •
            G.symm ((T (f z)).1)) R ∧
          InjOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (-μ * p.2) •
            G.symm (B p.1)) ((J '' R) ∪ C) := by
  let v₀ := min 1 (min (ε / 8) (t₀ / 8))
  have hv₀ : 0 < v₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hv₀1 : v₀ ≤ 1 := min_le_left _ _
  have hv₀ε : v₀ ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hv₀τ : v₀ ≤ t₀ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hvsq : v₀ ^ 2 ≤ v₀ := by nlinarith
  have hv₀t : v₀ ^ 2 / 2 < t₀ / 4 := by nlinarith
  have hsmall : v₀ ^ 2 / 2 - (-ε / 2) < s * h ^ 2 / 16 := by nlinarith
  have hkh : 5 * h / 8 < h := by linarith
  have hlow : (1 - (5 * h / 8) ^ 2) * (v₀ ^ 2 + 2 * s) / 2 - s < -ε / 2 := by
    have hn := mul_nonneg (sq_nonneg (5 * h / 8)) (sq_nonneg v₀)
    nlinarith
  refine ⟨v₀, hv₀, hv₀t, ?_⟩
  intro j hj R J C
  have hjpos : 0 < j := (half_pos ht₀).trans hj.1
  have hRU : R ⊆ U := by
    intro z hz
    apply hrawU ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
      ⟨by linarith [hz.2.2.1], hz.2.2.2.trans (hj.2.trans ht₀d).le⟩ z
      (hz.1.trans hkh.le)
    ring
  obtain ⟨hK, hpoints⟩ :=
    isCompact_image_saddle_half_band_and_cutoff_model B T
      hs hh hh1 hkh (show -ε ≤ -ε / 2 by linarith) (hj.2.trans ht₀d).le hσ hv₀
      hv₀t hsmall hθ0 hθformula hKV hVreg hTmodel
  have hκzero (u : ℝ) (hu : h / 2 ≤ |u|) : κ u = 0 := by
    apply κ.zero_of_le_dist
    simpa only [hκout, dist_zero_right, Real.norm_eq_abs] using hu
  obtain ⟨hCcompact, ρproj, hρproj, hinj⟩ :=
    exists_injOn_exp_smul_saddle_cutoff_union_wall B G
      (κ.contDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) (fun u => κ.nonneg)
      hs.le ht₀ hσ hh1 (show 7 * h / 8 < h by linarith) hr (v₀ := 2 * v₀)
      (by positivity) (by nlinarith) hκzero hcurve hVside hcurveVside
      hside hK (fun p hp => (hpoints p hp).1)
      (fun p hp => by have hv := (hpoints p hp).2.1; linarith)
      (fun p hp => (hpoints p hp).2.2.2) (a := -ε / 2) (b := j)
  have hJactual (z : ℝ × ℝ) (hz : z ∈ R) :
      (B (J z).1, c + s + (J z).2) = T (f z) := by
    rw [hgraph z (hRU hz)]
    change (B (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1),
      c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) = _
    apply Prod.ext
    · exact B.apply_symm_apply _
    · rw [hTheight]
      dsimp only
      ring
  have hJinj : Function.Injective J := by
    intro z w heq
    have hfst := congrArg (fun p : (ℝ × ℝ) × ℝ => B p.1) heq
    have hsnd := congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) heq
    change B (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1) =
      B (B.symm (T (B w, c + (1 - w.1 ^ 2) * (w.2 ^ 2 + 2 * s) / 2)).1) at hfst
    simp only [B.apply_symm_apply] at hfst
    have he : T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) =
        T (B w, c + (1 - w.1 ^ 2) * (w.2 ^ 2 + 2 * s) / 2) := by
      apply Prod.ext hfst
      rw [hTheight, hTheight]
      change c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 =
        c + (1 - w.1 ^ 2) * (w.2 ^ 2 + 2 * s) / 2
      change (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s =
        (1 - w.1 ^ 2) * (w.2 ^ 2 + 2 * s) / 2 - s at hsnd
      linarith
    exact B.injective (congrArg Prod.fst (T.injective he))
  refine ⟨isCompact_saddle_half_band (hkh.trans hh1),
    zero_mem_interior_saddle_half_band (by positivity) (by linarith) hjpos hv₀,
    hRU, hK, hCcompact, hJactual, ?_, ?_, ρproj, hρproj, ?_⟩
  · intro p hp
    exact hpoints p hp
  · intro z hz hzu
    exact saddle_half_band_side_positive (by positivity) (hkh.trans hh1) hσ hlow hzu hz.2.1 hz.2.2.1
  · intro μ hμ
    refine ⟨?_, hinj μ hμ⟩
    intro z hz w hw hproj
    apply hJinj
    apply hinj μ hμ (Or.inl (mem_image_of_mem J hz)) (Or.inl (mem_image_of_mem J hw))
    change Real.exp (-μ * (J z).2) • G.symm
      (T (f z)).1 =
        Real.exp (-μ * (J w).2) • G.symm
          (T (f w)).1 at hproj
    rw [← congrArg Prod.fst (hJactual z hz), ← congrArg Prod.fst (hJactual w hw)] at hproj
    exact hproj



theorem exists_contDiffOn_exp_smul_saddle_band_cutoff_graph
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    {s τ σ k r v₀ a b : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hcurve : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hκV : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {X Y : Set (ℝ × ℝ)} (hX : IsCompact X) (hY : IsCompact Y)
    (hYX : Y ⊆ interior X)
    (hwidth : ∀ z ∈ X, z.1 ∈ Ioo (-k) k)
    (hbottom : ∀ z ∈ X, -v₀ ≤ σ * z.2) :
    let A : ℝ → ℝ := fun t =>
      (1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * (τ - t)
    let C := B.trans G.symm
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      ∃ O : Set F, IsOpen O ∧ ∃ g : F → ℝ, ContDiffOn ℝ ∞ g O ∧
        {p : F × ℝ | C.symm (Real.exp (μ * p.2) • p.1) ∈ interior Y ∧ p.2 ∈ Ioo a b ∧
          (1 - (C.symm (Real.exp (μ * p.2) • p.1)).1 ^ 2) *
              ((C.symm (Real.exp (μ * p.2) • p.1)).2 ^ 2 + 2 * s) / 2 - s - τ +
            κ (C.symm (Real.exp (μ * p.2) • p.1)).1 * A p.2 = 0} =
              {p : F × ℝ | p.1 ∈ O ∧ p.2 = g p.1} := by
  intro A C
  let L : (ℝ × ℝ) ≃L[ℝ] F := B.mfderivToContinuousLinearEquiv (by simp) (0, 0)
  let : FiniteDimensional ℝ F := FiniteDimensional.of_injective L.symm.toLinearMap L.symm.injective
  let Q : F → ℝ := fun x =>
    (1 - (B.symm x).1 ^ 2) * ((B.symm x).2 ^ 2 + 2 * s) / 2
  let f : F → ℝ := fun x => Q (G x) - s - τ
  have hQ : ContDiff ℝ ∞ Q :=
    ((contDiff_const.sub (B.symm.contDiff.fst.pow 2)).mul
      ((B.symm.contDiff.snd.pow 2).add contDiff_const)).div_const 2
  have hf : ContDiff ℝ ∞ f := (hQ.comp G.contDiff).sub contDiff_const |>.sub contDiff_const
  have hA : ContDiff ℝ ∞ A := by
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using (Real.smoothTransition.contDiff_one_sub_mul_sub
      (τ / 4) (τ / 2) τ)
  have hAn (t : ℝ) : deriv A t ≤ 0 := by
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using Real.smoothTransition.deriv_one_sub_mul_sub_nonpos
      (show τ / 4 < τ / 2 by linarith) (show τ / 2 ≤ τ by linarith) t
  have hAz (t : ℝ) (ht : deriv A t = 0) : A t = 0 := by
    have htlarge : τ / 2 ≤ t := by
      by_contra hn
      have heq : τ / 2 - τ / 4 = τ / 4 := by ring
      have hneg : deriv A t < 0 := by
        simpa only [heq] using Real.smoothTransition.deriv_one_sub_mul_sub_neg
          (show τ / 4 < τ / 2 by linarith) (show τ / 2 ≤ τ by linarith) (lt_of_not_ge hn)
      exact (ne_of_lt hneg) ht
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using Real.smoothTransition.one_sub_mul_sub_eq_zero
      (c := τ) (show τ / 4 < τ / 2 by linarith) htlarge
  let κG : F → ℝ := fun x => κ (B.symm (G x)).1
  have hκG : ContDiff ℝ ∞ κG := hκ.comp (B.symm.contDiff.comp G.contDiff).fst
  have hinner : C '' Y ⊆ interior (C '' X) := by
    change C.toHomeomorph '' Y ⊆ interior (C.toHomeomorph '' X)
    rw [← C.toHomeomorph.image_interior]
    exact image_mono hYX
  obtain ⟨δ, hδ, hgraph⟩ := DifferentialGeometry.Analysis.exists_contDiffOn_exp_smul_add_mul_zero_set_graph
    hf hκG hA (fun x => hκnonneg _) (hX.image C.continuous) (hY.image C.continuous) hinner
    (fun t _ => hAn t) (fun t _ => hAz t) (a := a) (b := b) (fderiv_saddle_band_height_comp_neg B G hs hτ hσ hk hr hv₀ hv₀τ
      hcurve hV hκV hside hwidth hbottom)
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  obtain ⟨O, hO, g, hg, heq⟩ := hgraph μ hμ
  refine ⟨O, hO, g, hg, ?_⟩
  rw [← heq]
  have hmem (x : F) : x ∈ interior (C '' Y) ↔ C.symm x ∈ interior Y := by
    change x ∈ interior (C.toHomeomorph '' Y) ↔ C.symm x ∈ interior Y
    rw [← C.toHomeomorph.image_interior]
    constructor
    · rintro ⟨z, hz, rfl⟩
      change C.symm (C z) ∈ interior Y
      simpa only [C.symm_apply_apply] using hz
    · intro hx
      exact ⟨C.symm x, hx, C.apply_symm_apply x⟩
  ext p
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [hmem]
  rfl


theorem exists_isOpen_graph_exp_smul_saddle_band_cutoff_of_isCompact
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    {s τ σ k r v₀ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hcurve : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hκV : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hwidth : ∀ p ∈ K, p.1.1 ∈ Ioo (-k) k)
    (hbottom : ∀ p ∈ K, -v₀ < σ * p.1.2)
    (hmodel : ∀ p ∈ K,
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - τ +
        κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - τ / 4) / (τ / 4))) * (τ - p.2)) = 0) :
    let C := B.trans G.symm
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      ∃ O : Set F, IsOpen O ∧ ∃ g : F → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∃ W : Set (F × ℝ), IsOpen W ∧
          (fun p : (ℝ × ℝ) × ℝ => (Real.exp (-μ * p.2) • C p.1, p.2)) '' K ⊆ W ∧
          W ⊆ {p | p.1 ∈ O} ∧
          W ∩ {p : F × ℝ |
            (1 - (C.symm (Real.exp (μ * p.2) • p.1)).1 ^ 2) *
                ((C.symm (Real.exp (μ * p.2) • p.1)).2 ^ 2 + 2 * s) / 2 - s - τ +
              κ (C.symm (Real.exp (μ * p.2) • p.1)).1 *
                ((1 - Real.smoothTransition ((p.2 - τ / 4) / (τ / 4))) * (τ - p.2)) = 0} =
            W ∩ {p : F × ℝ | p.2 = g p.1} := by
  intro C
  let S : Set (ℝ × ℝ) := Prod.fst '' K
  have hS : IsCompact S := hK.image continuous_fst
  let U : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo (-k) k ∧ -v₀ < σ * z.2}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hSU : S ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hwidth p hp, hbottom p hp⟩
  obtain ⟨ρ, hρ, hρU⟩ := hS.exists_cthickening_subset_open hU hSU
  let X := cthickening ρ S
  let Y := cthickening (ρ / 2) S
  have hYX : Y ⊆ interior X :=
    (cthickening_subset_thickening' hρ (half_lt_self hρ) S).trans
      (thickening_subset_interior_cthickening ρ S)
  have hSY : S ⊆ interior Y := (self_subset_thickening (half_pos hρ) S).trans
    (thickening_subset_interior_cthickening (ρ / 2) S)
  obtain ⟨M, _, hM⟩ := (hK.image continuous_snd).isBounded.exists_pos_norm_le
  have htime (p : (ℝ × ℝ) × ℝ) (hp : p ∈ K) : p.2 ∈ Ioo (-M - 1) (M + 1) := by
    have ht := hM p.2 (mem_image_of_mem Prod.snd hp)
    rw [Real.norm_eq_abs, abs_le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨δ, hδ, hgraphs⟩ := exists_contDiffOn_exp_smul_saddle_band_cutoff_graph
    B G hκ hκnonneg hs hτ hσ hk hr hv₀ hv₀τ hcurve hV hκV hside
    (hS.cthickening (r := ρ)) (hS.cthickening (r := ρ / 2)) hYX
    (fun z hz => (hρU hz).1) (fun z hz => (hρU hz).2.le) (a := -M - 1) (b := M + 1)
  refine ⟨δ, hδ, fun μ hμ => ?_⟩
  obtain ⟨O, hO, g, hg, hgraph⟩ := hgraphs μ hμ
  let A : ℝ → ℝ := fun t =>
    (1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * (τ - t)
  let f : F × ℝ → ℝ := fun p =>
    (1 - (C.symm (Real.exp (μ * p.2) • p.1)).1 ^ 2) *
        ((C.symm (Real.exp (μ * p.2) • p.1)).2 ^ 2 + 2 * s) / 2 - s - τ +
      κ (C.symm (Real.exp (μ * p.2) • p.1)).1 * A p.2
  let V : Set (F × ℝ) := {p | C.symm (Real.exp (μ * p.2) • p.1) ∈ interior Y ∧
    p.2 ∈ Ioo (-M - 1) (M + 1)}
  have hVe : IsOpen V := (isOpen_interior.preimage
    (C.symm.continuous.comp (by fun_prop))).inter (isOpen_Ioo.preimage continuous_snd)
  let W := V ∩ {p : F × ℝ | p.1 ∈ O}
  have hWe : IsOpen W := hVe.inter (hO.preimage continuous_fst)
  have hgraph' : V ∩ {p | f p = 0} = {p : F × ℝ | p.1 ∈ O ∧ p.2 = g p.1} := by
    convert hgraph using 1
    ext p
    change ((_ ∧ _) ∧ _) ↔ (_ ∧ _ ∧ _)
    exact and_assoc
  have hKgraph (p : (ℝ × ℝ) × ℝ) (hp : p ∈ K) :
      (Real.exp (-μ * p.2) • C p.1, p.2) ∈ V ∩ {q | f q = 0} := by
    have heq : C.symm (Real.exp (μ * p.2) • (Real.exp (-μ * p.2) • C p.1)) = p.1 := by
      rw [smul_smul, ← Real.exp_add, show μ * p.2 + -μ * p.2 = 0 by ring,
        Real.exp_zero, one_smul, C.symm_apply_apply]
    refine ⟨⟨?_, htime p hp⟩, ?_⟩
    · change C.symm (Real.exp (μ * p.2) • (Real.exp (-μ * p.2) • C p.1)) ∈ interior Y
      rw [heq]
      exact hSY (mem_image_of_mem Prod.fst hp)
    · change f (Real.exp (-μ * p.2) • C p.1, p.2) = 0
      dsimp only [f]
      rw [heq]
      exact hmodel p hp
  refine ⟨O, hO, g, hg, W, hWe, ?_, inter_subset_right, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKgraph p hp).1, (hgraph'.subset (hKgraph p hp)).1⟩
  · ext p
    change (p ∈ W ∧ f p = 0) ↔ (p ∈ W ∧ p.2 = g p.1)
    constructor
    · rintro ⟨hp, hz⟩
      exact ⟨hp, (hgraph'.subset ⟨hp.1, hz⟩).2⟩
    · rintro ⟨hp, heq⟩
      exact ⟨hp, (hgraph'.symm.subset ⟨hp.2, heq⟩).2⟩

theorem saddle_cutoff_half_band_coordinates_and_height
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F)
    (T : (F × ℝ) ≃ₘ[ℝ] (F × ℝ))
    {c s h ε d t₀ j v₀ σ : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) (hjd : j ≤ d) (hjt : j ≤ t₀)
    {θ : ℝ × ℝ → ℝ} (hθle : ∀ q, θ q ≤ 1)
    {V : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hVreg : ∀ q ∈ V, θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
      (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
        0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (t₀ - q.1)) / q.2.2 ^ 2))
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1)) :
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
      (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    ∀ z ∈ R, (J z).1.1 = z.1 ∧
      (1 - (J z).1.1 ^ 2) * ((J z).1.2 ^ 2 + 2 * s) / 2 ≤ s + t₀ := by
  intro R J z hz
  let t := (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
  have ht : t ∈ Icc (-ε) d := ⟨by dsimp only [t]; linarith [hz.2.2.1], hz.2.2.2.trans hjd⟩
  have htt₀ : t ≤ t₀ := hz.2.2.2.trans hjt
  have hzV : (t, z) ∈ V := hKV ⟨ht, hz.1.trans (by linarith), by dsimp only [t]; ring⟩
  have hJmodel : (J z).1 = saddleBandCurve z (θ (t, z.1) * (t₀ - t)) := by
    have heq := hTmodel (t, z) hzV
    have hc : c + s + t = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 := by dsimp only [t]; ring
    rw [hc] at heq
    change B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1 = _
    rw [heq, B.symm_apply_apply]
  refine ⟨by rw [hJmodel]; rfl, ?_⟩
  rw [hJmodel]
  rcases hVreg (t, z) hzV with hzero | ⟨hu, hv, hrad⟩
  · rw [hzero, saddleBandCurve_zero]
    dsimp only [t] at htt₀
    linarith
  · have heq := DifferentialGeometry.Analysis.ODE.saddleBandCurve_height hu hv hrad.le (0 : ℝ) s
    simp only [zero_add] at heq
    rw [heq]
    have hshift := mul_le_mul_of_nonneg_right (hθle (t, z.1)) (sub_nonneg.mpr htt₀)
    rw [one_mul] at hshift
    dsimp only [t] at hshift ⊢
    linarith

theorem reference_cylinder_subset_image_of_saddle_cutoff
    {F ι : Type*} (B : (ℝ × ℝ) → F) (T : F × ℝ → F × ℝ)
    {S : Set (F × ℝ)} {C : Set F} {s h t₀ ε d ℓ σ : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hh1 : h < 1) (ht₀ : 0 ≤ t₀)
    (hε : ε < s * h ^ 2 / 16) (hσ : σ ^ 2 = 1)
    {θ : ℝ × ℝ → ℝ} (hθ : ∀ t u, h / 2 ≤ |u| → θ (t, u) = 1)
    (hgraph : ∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → (B z, ℓ + t) ∈ S)
    (hmodel : ∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t →
      T (B z, ℓ + t) = (B (saddleBandCurve z (θ (t, z.1) * (t₀ - t))), ℓ + t))
    {γ : ℝ × ι → F}
    (hclosing : ∀ t ∈ Icc (-ε) d, ∀ u, (γ (t, u), ℓ + t) ∈ S)
    (hTclosing : ∀ t ∈ Icc (-ε) d, ∀ u,
      T (γ (t, u), ℓ + t) = (γ (t₀, u), ℓ + t))
    (hC : C = B '' (saddleBandLevelCurve s t₀ σ '' Icc (-h) h) ∪
      range (fun u => γ (t₀, u))) :
    (C \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-(h / 2)) (h / 2))) ×ˢ
      Icc (ℓ - ε) (ℓ + d) ⊆ T '' S := by
  rintro ⟨y, v⟩ ⟨⟨hy, hyA⟩, hv⟩
  have ht : v - ℓ ∈ Icc (-ε) d := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [hC] at hy
  rcases hy with hyselected | hyclosing
  · obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hyselected
    have hout : h / 2 ≤ |u| := by
      by_contra hn
      exact hyA ⟨_, ⟨u, abs_lt.mp (lt_of_not_ge hn), rfl⟩, rfl⟩
    have hsq : h ^ 2 / 4 ≤ u ^ 2 := by
      have hm := mul_self_le_mul_self (show 0 ≤ h / 2 by positivity) hout
      nlinarith only [hm, sq_abs u]
    have hrad : 0 < v - ℓ + s * u ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq hs
      have hnonneg := mul_nonneg hs (sq_nonneg h)
      nlinarith only [ht.1, hε, hm, hnonneg]
    have hunit : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    let z := saddleBandLevelCurve s (v - ℓ) σ u
    have hzwidth : |z.1| ≤ h := abs_le.mpr hu
    have hzlevel : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + (v - ℓ) := by
      simpa only [zero_add] using saddleBandLevelCurve_height_of_nonneg hrad.le hσ hunit (0 : ℝ)
    have hTV := hmodel (v - ℓ) ht z hzwidth hzlevel
    change T (B z, ℓ + (v - ℓ)) =
      (B (saddleBandCurve z (θ (v - ℓ, u) * (t₀ - (v - ℓ)))), ℓ + (v - ℓ)) at hTV
    rw [hθ (v - ℓ) u hout, one_mul,
      saddleBandCurve_saddleBandLevelCurve hrad
        (add_nonneg ht₀ (mul_nonneg hs (sq_nonneg u))) hσ hunit] at hTV
    exact ⟨(B z, ℓ + (v - ℓ)), hgraph (v - ℓ) ht z hzwidth hzlevel,
      hTV.trans (Prod.ext rfl (by ring))⟩
  · obtain ⟨u, hu⟩ := hyclosing
    exact ⟨(γ (v - ℓ, u), ℓ + (v - ℓ)), hclosing (v - ℓ) ht u,
      (hTclosing (v - ℓ) ht u).trans (Prod.ext hu (by ring))⟩


theorem exists_isOpen_graph_image_saddle_cutoff_of_isCompact
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    {s τ σ k r v₀ ℓ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hcurve : ∀ u ∈ Ioo (-k) k, B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hκV : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hwidth : ∀ p ∈ K, p.1.1 ∈ Ioo (-k) k)
    (hbottom : ∀ p ∈ K, -v₀ < σ * p.1.2)
    (hmodel : ∀ p ∈ K,
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - τ +
        κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - τ / 4) / (τ / 4))) * (τ - p.2)) = 0)
    {θ : ℝ × ℝ → ℝ}
    (hθformula : ∀ t u, θ (t, u) =
      1 - (1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * κ u)
    {Z S : Set (F × ℝ)} (hZ : IsOpen Z)
    (hZeq : Z ∩ S = Z ∩ {q | (1 - (B.symm q.1).1 ^ 2) * ((B.symm q.1).2 ^ 2 + 2 * s) / 2 =
      s + (q.2 - ℓ) + θ (q.2 - ℓ, (B.symm q.1).1) * (τ - (q.2 - ℓ))})
    (hKZ : (fun p : (ℝ × ℝ) × ℝ => (B p.1, ℓ + p.2)) '' K ⊆ Z)
    (hKτ : ∀ p ∈ K, p.2 < τ) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
      ∀ (Q : (F × ℝ) ≃ₘ[ℝ] (F × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ) (α : ℝ), 0 < α →
        (∀ t ≤ ℓ + τ, ∀ y, Q (y, t) = ((α * Real.exp (-μ * t)) • G.symm y, ψ t)) →
        ∃ O : Set F, IsOpen O ∧ ∃ g : F → ℝ, ContDiffOn ℝ ∞ g O ∧
          ∃ W : Set (F × ℝ), IsOpen W ∧
            Q '' ((fun p : (ℝ × ℝ) × ℝ => (B p.1, ℓ + p.2)) '' K) ⊆ W ∧
            W ⊆ Q '' Z ∧ W ⊆ {p | p.1 ∈ O} ∧
            W ∩ Q '' S = W ∩ {p | p.2 = g p.1} := by
  obtain ⟨δ, hδ, hgraphs⟩ := exists_isOpen_graph_exp_smul_saddle_band_cutoff_of_isCompact
    B G hκ hκnonneg hs hτ hσ hk hr hv₀ hv₀τ hcurve hV hκV hside hK hwidth hbottom hmodel
  refine ⟨δ, hδ, fun μ hμ Q ψ α hα hQlow => ?_⟩
  obtain ⟨Og, hOg, gg, hgg, Wg, hWg, hKg, hWOg, hgeq⟩ := hgraphs μ hμ
  let P : F × ℝ → F × ℝ := fun q =>
    (Real.exp (-μ * (q.2 - ℓ)) • G.symm q.1, q.2 - ℓ)
  let Kphys : Set (F × ℝ) :=
    (fun q : (ℝ × ℝ) × ℝ => (B q.1, ℓ + q.2)) '' (K)
  have hKP (q : F × ℝ) (hq : q ∈ Kphys) : P q ∈ Wg := by
    obtain ⟨w, hw, rfl⟩ := hq
    have hm := hKg (mem_image_of_mem _ hw)
    change (Real.exp (-μ * w.2) • G.symm (B w.1), w.2) ∈ Wg at hm
    simpa only [P, add_sub_cancel_left] using hm
  have hKtime (q : F × ℝ) (hq : q ∈ Kphys) : q.2 < ℓ + τ := by
    obtain ⟨w, hw, rfl⟩ := hq
    have ht := hKτ w hw
    dsimp only
    linarith only [ht]
  have hactualGraph (q : F × ℝ) (hqZ : q ∈ Z) (hqW : P q ∈ Wg) :
      q ∈ S ↔ (P q).2 = gg (P q).1 := by
    have hcancel : (B.trans G.symm).symm
        (Real.exp (μ * (P q).2) • (P q).1) = B.symm q.1 := by
      dsimp only [P]
      rw [smul_smul, ← Real.exp_add,
        show μ * (q.2 - ℓ) + -μ * (q.2 - ℓ) = 0 by ring,
        Real.exp_zero, one_smul]
      change B.symm (G (G.symm q.1)) = B.symm q.1
      rw [G.apply_symm_apply]
    have hgiff := Set.ext_iff.mp hgeq (P q)
    simp only [mem_inter_iff, mem_ofPred_eq, hqW, true_and] at hgiff
    rw [hcancel] at hgiff
    have hsiff := Set.ext_iff.mp hZeq q
    simp only [mem_inter_iff, mem_ofPred_eq, hqZ, true_and] at hsiff
    rw [← hgiff]
    rw [hsiff, hθformula]
    dsimp only [P]
    constructor <;> intro heq <;> nlinarith only [heq]
  apply Diffeomorph.exists_isOpen_graph_image_of_exponential_formula
    G Q ψ (k := α * Real.exp (-μ * ℓ))
    (μ := μ) (ℓ := ℓ) (a := ℓ + τ)
    (mul_pos hα (Real.exp_pos _)).ne' ?_ hOg hgg hWg hWOg hZ
    hactualGraph hKZ hKtime hKP
  intro q hq
  rw [show q = (q.1, q.2) from rfl, hQlow q.2 hq.le]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [smul_smul, mul_assoc, ← Real.exp_add,
    show -μ * ℓ + -μ * (q.2 - ℓ) = -μ * q.2 by ring]

theorem reference_cylinder_subset_image_of_saddle_band
    {F ι : Type*} (B : (ℝ × ℝ) → F) (T : F × ℝ → F × ℝ)
    {S : Set (F × ℝ)} {C : Set F} {s h t₀ a ℓ σ : ℝ}
    (hs : 0 ≤ s) (hh1 : h < 1) (ha : 0 < a) (hσ : σ ^ 2 = 1)
    (hgraph : ∀ t ∈ Icc a t₀, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → (B z, ℓ + t) ∈ S)
    (hmodel : ∀ t ∈ Icc a t₀, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t →
      T (B z, ℓ + t) = (B (saddleBandCurve z (t₀ - t)), ℓ + t))
    {γ : ℝ × ι → F}
    (hclosing : ∀ t ∈ Icc a t₀, ∀ u, (γ (t, u), ℓ + t) ∈ S)
    (hTclosing : ∀ t ∈ Icc a t₀, ∀ u,
      T (γ (t, u), ℓ + t) = (γ (t₀, u), ℓ + t))
    (hC : C = B '' (saddleBandLevelCurve s t₀ σ '' Icc (-h) h) ∪
      range (fun u => γ (t₀, u))) :
    C ×ˢ Icc (ℓ + a) (ℓ + t₀) ⊆ T '' S := by
  rintro ⟨y, v⟩ ⟨hy, hv⟩
  have ht : v - ℓ ∈ Icc a t₀ := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have htpos : 0 < v - ℓ := ha.trans_le ht.1
  rw [hC] at hy
  rcases hy with hyselected | hyclosing
  · obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hyselected
    have hunit : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    let z := saddleBandLevelCurve s (v - ℓ) σ u
    have hzwidth : |z.1| ≤ h := abs_le.mpr hu
    have hzlevel : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + (v - ℓ) := by
      simpa only [zero_add] using saddleBandLevelCurve_height hs htpos hσ hunit (0 : ℝ)
    have hTV := hmodel (v - ℓ) ht z hzwidth hzlevel
    rw [show z = saddleBandLevelCurve s (v - ℓ) σ u from rfl,
      saddleBandCurve_saddleBandLevelCurve
        (add_pos_of_pos_of_nonneg htpos (mul_nonneg hs (sq_nonneg u)))
        (add_nonneg (htpos.le.trans ht.2) (mul_nonneg hs (sq_nonneg u))) hσ hunit] at hTV
    exact ⟨(B z, ℓ + (v - ℓ)), hgraph (v - ℓ) ht z hzwidth hzlevel,
      hTV.trans (Prod.ext rfl (by ring))⟩
  · obtain ⟨u, hu⟩ := hyclosing
    exact ⟨(γ (v - ℓ, u), ℓ + (v - ℓ)), hclosing (v - ℓ) ht u,
      (hTclosing (v - ℓ) ht u).trans (Prod.ext hu (by ring))⟩

theorem saddle_lower_band_inter_cap_circle_subset
    {F : Type*} [SeminormedAddCommGroup F]
    (B : (ℝ × ℝ) → F) (G : F → F)
    {s t₀ δ σ h k R r v₀ : ℝ} (hs : 0 ≤ s) (ht₀ : 0 < t₀)
    (ht₀δ : t₀ < δ) (hσ : σ ^ 2 = 1) (hh1 : h < 1) (hkh : k < h)
    (hv₀ : 0 ≤ v₀) (hv₀t : v₀ ^ 2 < 2 * t₀)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-R) R)
    (hclear : ∀ a < t₀, ∃ ρ > 0, cthickening ρ
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-R) R ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
          (G '' closedBall 0 r)ᶜ)
    {K : Set (ℝ × ℝ)}
    (hwidth : ∀ z ∈ K, |z.1| ≤ k)
    (hbottom : ∀ z ∈ K, -v₀ ≤ σ * z.2)
    (henergy : ∀ z ∈ K, (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + t₀) :
    (B '' K) ∩ (G '' sphere 0 r) ⊆ B '' (saddleBandLevelCurve s t₀ σ '' Icc (-k) k) := by
  rintro y ⟨⟨z, hz, rfl⟩, hyC⟩
  have hu : z.1 ∈ Icc (-h) h := abs_le.mp ((hwidth z hz).trans hkh.le)
  have hui : z.1 ∈ Ioo (-1 : ℝ) 1 := by
    have hu' := abs_le.mp (hwidth z hz)
    exact ⟨by linarith [hu'.1], hu'.2.trans_lt (hkh.trans hh1)⟩
  have hden : 0 < 1 - z.1 ^ 2 := by nlinarith [hui.1, hui.2]
  have hhigh := saddleBandLevelCurve_height hs (ht₀.trans ht₀δ) hσ hui (0 : ℝ)
  have hhighbound := (hupper z.1 hu).2
  have hR : 0 ≤ R := by linarith [hhighbound.1, hhighbound.2]
  have hvsq : z.2 ^ 2 < (saddleBandLevelCurve s δ σ z.1).2 ^ 2 := by
    have hq := henergy z hz
    simp only [zero_add, saddleBandLevelCurve] at hhigh
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hden.le
    dsimp only [saddleBandLevelCurve] at hm
    nlinarith
  have hzrect : z ∈ Icc (-h) h ×ˢ Icc (-R) R := by
    refine ⟨hu, ?_⟩
    have hsquare : (saddleBandLevelCurve s δ σ z.1).2 ^ 2 ≤ R ^ 2 := by
      nlinarith [hhighbound.1, hhighbound.2]
    constructor <;> nlinarith
  have hyD : B z ∈ G '' closedBall 0 r := image_mono sphere_subset_closedBall hyC
  have hlevel : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t₀ := by
    apply le_antisymm (henergy z hz)
    by_contra hn
    have hlt : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s < t₀ := by linarith
    obtain ⟨ρ, _, hρ⟩ := hclear _ hlt
    exact hρ (self_subset_cthickening _ ⟨z, ⟨hzrect, by linarith⟩, rfl⟩) hyD
  have hzcurve := eq_saddleBandLevelCurve_of_height_eq_of_lower_bound hs hσ hv₀ hv₀t
    (hbottom z hz) hlevel
  exact ⟨z, ⟨z.1, abs_le.mp (hwidth z hz), hzcurve.symm⟩, rfl⟩

private theorem reference_level_mem_image_saddle_cutoff_half_band
    {F : Type*} (B : (ℝ × ℝ) → F) (T : F × ℝ → F × ℝ)
    {s k a j v₀ σ ℓ τ t u : ℝ}
    (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hk : k < 1) (hv₀ : 0 ≤ v₀)
    (hσ : σ ^ 2 = 1) (ht : t ∈ Icc a j) (hu : |u| ≤ k)
    (hrad : 0 < t + s * u ^ 2)
    {θ : ℝ × ℝ → ℝ} (hθ : θ (t, u) = 1)
    (hmodel : ∀ z : ℝ × ℝ, |z.1| ≤ k → -v₀ ≤ σ * z.2 →
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j →
      T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) =
        (B (saddleBandCurve z (θ (((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s), z.1) *
          (τ - ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)))),
          ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))) :
    (B (saddleBandLevelCurve s τ σ u), t) ∈
      (fun z : ℝ × ℝ =>
        ((T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))).1,
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) ''
        {z : ℝ × ℝ | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
          a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j} := by
  have hunit : u ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hu.trans_lt hk)
  let z := saddleBandLevelCurve s t σ u
  have hlevel : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = t := by
    have heq := saddleBandLevelCurve_height_of_nonneg hrad.le hσ hunit (0 : ℝ)
    dsimp only [z]
    linarith only [heq]
  have hbottom : -v₀ ≤ σ * z.2 := by
    change -v₀ ≤ σ * (σ * Real.sqrt (2 * (t + s * u ^ 2) / (1 - u ^ 2)))
    rw [← mul_assoc, ← pow_two, hσ, one_mul]
    exact (neg_nonpos.mpr hv₀).trans (Real.sqrt_nonneg _)
  refine ⟨z, ⟨hu, hbottom, by simpa only [hlevel] using ht.1,
    by simpa only [hlevel] using ht.2⟩, ?_⟩
  have hm := hmodel z hu hbottom (hlevel ▸ ht.1) (hlevel ▸ ht.2)
  dsimp only
  rw [hlevel] at hm ⊢
  change T (B z, ℓ + t) =
    (B (saddleBandCurve z (θ (t, u) * (τ - t))), ℓ + t) at hm
  rw [hθ, one_mul, show z = saddleBandLevelCurve s t σ u from rfl,
    saddleBandCurve_saddleBandLevelCurve hrad
      (add_nonneg hτ (mul_nonneg hs (sq_nonneg u))) hσ hunit] at hm
  exact congrArg (fun x : F × ℝ => (x.1, t)) hm

theorem reference_cylinder_subset_image_saddle_cutoff_half_band
    {F : Type*} (B : (ℝ × ℝ) → F) (T : F × ℝ → F × ℝ)
    {s h k ε j v₀ σ ℓ τ : ℝ} {C : Set F}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hτ : 0 < τ) (hk : k < 1) (hv₀ : 0 ≤ v₀)
    (hσ : σ ^ 2 = 1) (hε : ε < s * h ^ 2 / 16)
    {θ : ℝ × ℝ → ℝ}
    (hθ : ∀ t u, τ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1)
    (hmodel : ∀ z : ℝ × ℝ, |z.1| ≤ k → -v₀ ≤ σ * z.2 →
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j →
      T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) =
        (B (saddleBandCurve z (θ (((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s), z.1) *
          (τ - ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)))),
          ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))) :
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    let J : (ℝ × ℝ) → F × ℝ := fun z =>
      ((T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    let S := J '' R ∪
      (C \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-k) k)) ×ˢ Icc (-ε / 2) j
    {p : F × ℝ | p.1 ∈ C ∧ p.2 ∈ Icc (-ε / 2) j ∧
      (τ / 2 ≤ p.2 ∨ p.1 ∉ B '' (saddleBandLevelCurve s τ σ '' Icc (-(h / 2)) (h / 2)))} ⊆ S := by
  intro R J S p hp
  by_cases hout : p.1 ∈ B '' (saddleBandLevelCurve s τ σ '' Ioo (-k) k)
  · obtain ⟨_, ⟨u, hu, rfl⟩, heq⟩ := hout
    have huabs : |u| ≤ k := (abs_lt.mpr hu).le
    have hbranch : τ / 2 ≤ p.2 ∨ h / 2 ≤ |u| := by
      rcases hp.2.2 with ht | hc
      · exact Or.inl ht
      · apply Or.inr
        by_contra hn
        exact hc ⟨_, ⟨u, ⟨(abs_lt.mp (lt_of_not_ge hn)).1.le, (abs_lt.mp (lt_of_not_ge hn)).2.le⟩, rfl⟩, heq⟩
    have hrad : 0 < p.2 + s * u ^ 2 := by
      rcases hbranch with ht | hu'
      · exact add_pos_of_pos_of_nonneg (by linarith only [ht, hτ])
          (mul_nonneg hs (sq_nonneg u))
      · have hsq := mul_self_le_mul_self (show 0 ≤ h / 2 by positivity) hu'
        have hsq' : h ^ 2 / 4 ≤ u ^ 2 := by nlinarith only [hsq, sq_abs u]
        have hmul := mul_le_mul_of_nonneg_left hsq' hs
        have hspos := mul_nonneg hs (sq_nonneg h)
        nlinarith only [hp.2.1.1, hε, hmul, hspos, sq_abs u]
    apply Or.inl
    change (p.1, p.2) ∈ J '' R
    rw [← heq]
    exact reference_level_mem_image_saddle_cutoff_half_band B T hs hτ.le hk hv₀ hσ
      hp.2.1 huabs hrad (hθ p.2 u hbranch) hmodel
  · exact Or.inr ⟨⟨hp.1, hout⟩, hp.2.1⟩

theorem exists_pos_on_exp_smul_saddle_cutoff_trace_of_isCompact
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    {s τ σ k r v₀ a b : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hcurve : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hκV : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hwidth : ∀ p ∈ K, p.1.1 ∈ Ioo (-k) k)
    (hbottom : ∀ p ∈ K, -v₀ < σ * p.1.2)
    (hmodel : ∀ p ∈ K,
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - τ +
        κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - τ / 4) / (τ / 4))) * (τ - p.2)) = 0)
    (htime : ∀ p ∈ K, p.2 ∈ Icc a b) :
    let C := B.trans G.symm
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ, ∀ p ∈ K, ∀ t ∈ Ico a p.2,
      let z := C.symm (Real.exp (μ * (t - p.2)) • C p.1)
      z.1 ∈ Ioo (-k) k ∧ -v₀ < σ * z.2 ∧
        0 < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s - τ +
          κ z.1 * ((1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * (τ - t)) := by
  intro C
  let S : Set (ℝ × ℝ) := Prod.fst '' K
  have hS : IsCompact S := hK.image continuous_fst
  let U : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo (-k) k ∧ -v₀ < σ * z.2}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hSU : S ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hwidth p hp, hbottom p hp⟩
  obtain ⟨ρ, hρ, hρU⟩ := hS.exists_cthickening_subset_open hU hSU
  let X := cthickening ρ S
  let Y := cthickening (ρ / 2) S
  have hYX : Y ⊆ interior X :=
    (cthickening_subset_thickening' hρ (half_lt_self hρ) S).trans
      (thickening_subset_interior_cthickening ρ S)
  have hSY : S ⊆ interior Y := (self_subset_thickening (half_pos hρ) S).trans
    (thickening_subset_interior_cthickening (ρ / 2) S)
  let A : ℝ → ℝ := fun t =>
    (1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * (τ - t)
  let Q : F → ℝ := fun x =>
    (1 - (B.symm x).1 ^ 2) * ((B.symm x).2 ^ 2 + 2 * s) / 2
  let f : F → ℝ := fun x => Q (G x) - s - τ
  have hQ : ContDiff ℝ ∞ Q :=
    ((contDiff_const.sub (B.symm.contDiff.fst.pow 2)).mul
      ((B.symm.contDiff.snd.pow 2).add contDiff_const)).div_const 2
  have hf : ContDiff ℝ ∞ f := (hQ.comp G.contDiff).sub contDiff_const |>.sub contDiff_const
  have hA : ContDiff ℝ ∞ A := by
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using (Real.smoothTransition.contDiff_one_sub_mul_sub
      (τ / 4) (τ / 2) τ)
  have hAn (t : ℝ) : deriv A t ≤ 0 := by
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using Real.smoothTransition.deriv_one_sub_mul_sub_nonpos
      (show τ / 4 < τ / 2 by linarith) (show τ / 2 ≤ τ by linarith) t
  have hAz (t : ℝ) (ht : deriv A t = 0) : A t = 0 := by
    have htlarge : τ / 2 ≤ t := by
      by_contra hn
      have heq : τ / 2 - τ / 4 = τ / 4 := by ring
      have hneg : deriv A t < 0 := by
        simpa only [heq] using Real.smoothTransition.deriv_one_sub_mul_sub_neg
          (show τ / 4 < τ / 2 by linarith) (show τ / 2 ≤ τ by linarith) (lt_of_not_ge hn)
      exact (ne_of_lt hneg) ht
    have heq : τ / 2 - τ / 4 = τ / 4 := by ring
    simpa only [heq] using Real.smoothTransition.one_sub_mul_sub_eq_zero
      (c := τ) (show τ / 4 < τ / 2 by linarith) htlarge
  let κG : F → ℝ := fun x => κ (B.symm (G x)).1
  have hκG : ContDiff ℝ ∞ κG := hκ.comp (B.symm.contDiff.comp G.contDiff).fst
  have hinner : C '' Y ⊆ interior (C '' X) := by
    change C.toHomeomorph '' Y ⊆ interior (C.toHomeomorph '' X)
    rw [← C.toHomeomorph.image_interior]
    exact image_mono hYX
  obtain ⟨δ, hδ, htrace⟩ := DifferentialGeometry.Analysis.exists_pos_on_exp_smul_add_mul_zero_set_trace
    (hf.of_le (by simp)) (hκG.of_le (by simp)) (hA.of_le (by simp))
    (fun x => hκnonneg _) ((hS.cthickening (r := ρ)).image C.continuous)
    ((hS.cthickening (r := ρ / 2)).image C.continuous) hinner
    (fun t _ => hAn t) (fun t _ => hAz t) (a := a) (b := b)
    (fderiv_saddle_band_height_comp_neg B G hs hτ hσ hk hr hv₀ hv₀τ hcurve hV hκV hside
      (fun z hz => (hρU hz).1) (fun z hz => (hρU hz).2.le))
  refine ⟨δ, hδ, fun μ hμ p hp t ht => ?_⟩
  have hpmodel : f (C p.1) + κG (C p.1) * A p.2 = 0 := by
    dsimp only [f, Q, κG]
    change (1 - (B.symm (G (G.symm (B p.1)))).1 ^ 2) *
      ((B.symm (G (G.symm (B p.1)))).2 ^ 2 + 2 * s) / 2 - s - τ +
      κ (B.symm (G (G.symm (B p.1)))).1 * A p.2 = 0
    rw [G.apply_symm_apply, B.symm_apply_apply]
    exact hmodel p hp
  obtain ⟨hx, hpos⟩ := htrace μ hμ (C p.1, p.2)
    ⟨mem_image_of_mem C (interior_subset (hSY (mem_image_of_mem Prod.fst hp))), htime p hp⟩
    hpmodel t ht
  have hzX : C.symm (Real.exp (μ * (t - p.2)) • C p.1) ∈ X := by
    obtain ⟨z, hz, heq⟩ := interior_subset hx
    rw [← heq, C.symm_apply_apply]
    exact hz
  refine ⟨(hρU hzX).1, (hρU hzX).2, ?_⟩
  exact hpos

private theorem saddle_height_le_on_exp_smul_trace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {s τ σ k r v₀ μ t b : ℝ} (hs : 0 ≤ s)
    (hσ : σ ^ 2 = 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ) (hμ : 0 < μ) (ht : t < b)
    (hcurve : ∀ u ∈ Ioo (-k) k, B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    (x : F)
    (hdomain : ∀ v ∈ Icc t b,
      (B.symm (G (Real.exp (μ * (v - b)) • x))).1 ∈ Ioo (-k) k ∧
        -v₀ ≤ σ * (B.symm (G (Real.exp (μ * (v - b)) • x))).2)
    (hstart : (1 - (B.symm (G x)).1 ^ 2) * ((B.symm (G x)).2 ^ 2 + 2 * s) / 2 ≤ s + τ)
    (hout : r ≤ ‖Real.exp (μ * (t - b)) • x‖) :
    (1 - (B.symm (G (Real.exp (μ * (t - b)) • x))).1 ^ 2) *
      ((B.symm (G (Real.exp (μ * (t - b)) • x))).2 ^ 2 + 2 * s) / 2 ≤ s + τ := by
  let z : ℝ → ℝ × ℝ := fun v => B.symm (G (Real.exp (μ * (v - b)) • x))
  let f : ℝ → ℝ := fun v => (1 - (z v).1 ^ 2) * ((z v).2 ^ 2 + 2 * s) / 2 - s - τ
  have hf : Continuous f := by dsimp [f, z]; fun_prop
  have hfb : f b ≤ 0 := by simpa [f, z, add_comm] using sub_nonpos.mpr hstart
  by_contra hn
  have hft : 0 < f t := by dsimp only [f, z]; linarith only [lt_of_not_ge hn]
  obtain ⟨v, hv, hvzero⟩ := intermediate_value_Icc' ht.le hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f b) (f t) from ⟨hfb, hft.le⟩)
  have htv : t < v := lt_of_le_of_ne hv.1 (fun heq => by
    rw [← heq] at hvzero
    exact hft.ne' hvzero)
  have hvlevel : (1 - (z v).1 ^ 2) * ((z v).2 ^ 2 + 2 * s) / 2 = s + τ := by
    change (1 - (z v).1 ^ 2) * ((z v).2 ^ 2 + 2 * s) / 2 - s - τ = 0 at hvzero
    linarith only [hvzero]
  have hvdom := hdomain v hv
  have hzcurve := eq_saddleBandLevelCurve_of_height_eq_of_lower_bound hs hσ hv₀ hv₀τ
    hvdom.2 hvlevel
  change z v = saddleBandLevelCurve s τ σ (z v).1 at hzcurve
  have hC : B (z v) ∈ G '' sphere 0 r := by
    rw [hzcurve]
    exact hcurve (z v).1 hvdom.1
  obtain ⟨y, hy, heq⟩ := hC
  have hynorm : ‖y‖ = r := mem_sphere_zero_iff_norm.mp hy
  have hyx : y = Real.exp (μ * (v - b)) • x := by
    apply G.injective
    exact heq.trans (B.apply_symm_apply _)
  rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hynorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hout
  have hxn : 0 < ‖x‖ := by
    have hmul : 0 < Real.exp (μ * (t - b)) * ‖x‖ := hr.trans_le hout
    exact (mul_pos_iff.mp hmul).resolve_right (fun h => (Real.exp_pos _).not_gt h.1) |>.2
  have hexp : Real.exp (μ * (t - b)) < Real.exp (μ * (v - b)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right htv b) hμ)
  have hnormlt := mul_lt_mul_of_pos_right hexp hxn
  linarith only [hnormlt, hynorm, hout]

theorem exists_disjoint_exp_smul_saddle_cutoff_trace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκnonneg : ∀ u, 0 ≤ κ u)
    {s τ σ k r v₀ a b ℓ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ)
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hcurve : ∀ u ∈ Ioo (-k) k, B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hκV : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V)
    (hside : ∀ z ∈ V, s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      B z ∈ G '' closedBall 0 r)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hwidth : ∀ p ∈ K, p.1.1 ∈ Ioo (-k) k)
    (hbottom : ∀ p ∈ K, -v₀ < σ * p.1.2)
    (hmodel : ∀ p ∈ K,
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - τ +
        κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - τ / 4) / (τ / 4))) * (τ - p.2)) = 0)
    (htime : ∀ p ∈ K, p.2 ∈ Icc a b)
    (henergy : ∀ p ∈ K, (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 ≤ s + τ)
    {θ : ℝ × ℝ → ℝ}
    (hθ : ∀ t u, θ (t, u) =
      1 - (1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * κ u)
    {S : Set (F × ℝ)}
    (hclear : Disjoint S (interior (G '' closedBall 0 r) ×ˢ Icc (ℓ + a) (ℓ + b)))
    (hwedge : ∀ t ∈ Icc a b, ∀ z : ℝ × ℝ, |z.1| ≤ k →
      s + t + θ (t, z.1) * (τ - t) < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + τ → (B z, ℓ + t) ∉ S) :
    ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ, ∀ p ∈ K, ∀ t ∈ Ico a p.2,
      (G (Real.exp (μ * (t - p.2)) • G.symm (B p.1)), ℓ + t) ∉ S := by
  obtain ⟨δ, hδ, htrace⟩ := exists_pos_on_exp_smul_saddle_cutoff_trace_of_isCompact
    B G hκ hκnonneg hs hτ hσ hk hr hv₀ hv₀τ hcurve hV hκV hside hK hwidth hbottom hmodel htime
  refine ⟨δ, hδ, fun μ hμ p hp t ht => ?_⟩
  let x := Real.exp (μ * (t - p.2)) • G.symm (B p.1)
  have htab : t ∈ Icc a b := ⟨ht.1, ht.2.le.trans (htime p hp).2⟩
  by_cases hinside : ‖x‖ < r
  · apply fun hm => disjoint_left.mp hclear hm
      (show (G x, ℓ + t) ∈ interior (G '' closedBall 0 r) ×ˢ Icc (ℓ + a) (ℓ + b) from ?_)
    refine ⟨?_, by dsimp only; linarith only [htab.1], by dsimp only; linarith only [htab.2]⟩
    change G x ∈ interior (G.toHomeomorph '' closedBall 0 r)
    rw [← G.toHomeomorph.image_interior, interior_closedBall (0 : F) hr.ne']
    exact mem_image_of_mem G (mem_ball_zero_iff.mpr hinside)
  · let z := B.symm (G x)
    have hzt := htrace μ hμ p hp t ht
    have hzenergy : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + τ := by
      apply saddle_height_le_on_exp_smul_trace B G hs hσ hr hv₀ hv₀τ hμ.1 ht.2 hcurve
        (G.symm (B p.1)) ?_ ?_ (le_of_not_gt hinside)
      · intro v hv
        rcases hv.2.eq_or_lt with rfl | hvlt
        · simpa only [sub_self, mul_zero, Real.exp_zero, one_smul, G.apply_symm_apply,
            B.symm_apply_apply] using And.intro (hwidth p hp) (hbottom p hp).le
        · have hvtrace := htrace μ hμ p hp v ⟨ht.1.trans hv.1, hvlt⟩
          exact ⟨hvtrace.1, hvtrace.2.1.le⟩
      · simpa only [G.apply_symm_apply, B.symm_apply_apply] using henergy p hp
    have hprofile : s + t + θ (t, z.1) * (τ - t) <
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 := by
      have hpos : 0 < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s - τ +
          κ z.1 * ((1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * (τ - t)) := hzt.2.2
      rw [hθ]
      nlinarith only [hpos]
    have hnot := hwedge t htab z (abs_lt.mpr hzt.1).le hprofile hzenergy
    simpa only [z, B.apply_symm_apply] using hnot

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/NormalForm/SaddleCutoffProjection.lean ======
