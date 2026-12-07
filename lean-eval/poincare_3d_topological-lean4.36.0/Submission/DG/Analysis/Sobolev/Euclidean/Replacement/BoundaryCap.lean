-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Interpolation/MonotoneArc.lean, DifferentialGeometry/Analysis/Integration/Measure/LipschitzDistortion.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Composition.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/LoopCone.lean, DifferentialGeometry/Analysis/Sobolev/Interpolation/BoundaryCap.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryLensEnergy.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryCap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.OrderClosed
import Submission.DG.Topology.LoopSpace.PeriodicExtension
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Submission.DG.Analysis.Calculus.Interpolation.RadialCone
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Polar
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Submission.DG.Analysis.Calculus.Interpolation.RadialLipschitzPasting
import Submission.DG.Analysis.Complex.BoundaryLens.Geometry
import Submission.DG.Analysis.Integration.BallBoundary
import Submission.DG.Analysis.Sobolev.Interval.ArcEnergy
import Submission.DG.Analysis.Complex.BoundaryLens.Parametrization
import Submission.DG.Topology.LoopSpace.WeaklyMonotone

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/MonotoneArc.lean ======
section


noncomputable section

open Set
open scoped NNReal

namespace CircleDeg1Lift

private theorem exists_monotone_affine_patch
    (f : CircleDeg1Lift) (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    ∃ h : ℝ → ℝ, Continuous h ∧ Monotone h ∧
      (∀ x ≤ b, h x = f a + ((f b - f a) / (b - a)) * (x - a)) ∧
      (∀ x, b ≤ x → h x = f x) ∧ h a = f a ∧
      (∀ K : ℝ≥0, LipschitzWith K f → LipschitzWith K h) := by
  let s := (f b - f a) / (b - a)
  let L := fun x : ℝ => f a + s * (x - a)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (f.monotone hab.le)) (sub_pos.mpr hab).le
  have hLa : L a = f a := by simp [L]
  have hLb : L b = f b := by
    dsimp only [L, s]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring
  have hLm : Monotone L := fun x y hxy => by
    dsimp only [L]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy a) hs) _
  let h := fun x : ℝ => if x ≤ b then L x else f x
  have hhc : Continuous h := by
    apply Continuous.if_le (by dsimp [L]; fun_prop) hf continuous_id continuous_const
    intro x hx
    change x = b at hx
    subst x
    exact hLb
  have hleft (x : ℝ) (hx : x ≤ b) : h x = L x := ite_eq_left hx
  have hright (x : ℝ) (hx : b ≤ x) : h x = f x := by
    rcases hx.eq_or_lt with rfl | hx
    · simp only [h, le_refl, ↓reduceIte, hLb]
    · exact ite_eq_right hx.not_ge
  have hhm : Monotone h := by
    intro x y hxy
    by_cases hy : y ≤ b
    · rw [hleft y hy, hleft x (hxy.trans hy)]
      exact hLm hxy
    · by_cases hx : x ≤ b
      · rw [hleft x hx, hright y (le_of_not_ge hy)]
        exact (hLm hx).trans (hLb ▸ f.monotone (le_of_not_ge hy))
      · rw [hright x (le_of_not_ge hx), hright y (le_of_not_ge hy)]
        exact f.monotone hxy
  refine ⟨h, hhc, hhm, hleft, hright, (hleft a hab.le).trans hLa, ?_⟩
  intro K hK
  have hfdiff {x y : ℝ} (hxy : x ≤ y) : f y - f x ≤ (K : ℝ) * (y - x) := by
    have h := hK.dist_le_mul y x
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (f.monotone hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)] using h
  have hsK : s ≤ K := (div_le_iff₀ (sub_pos.mpr hab)).mpr (hfdiff hab.le)
  have hLdiff {x y : ℝ} (hxy : x ≤ y) : L y - L x ≤ (K : ℝ) * (y - x) := by
    calc
      L y - L x = s * (y - x) := by dsimp only [L]; ring
      _ ≤ (K : ℝ) * (y - x) := mul_le_mul_of_nonneg_right hsK (sub_nonneg.mpr hxy)
  have hhdiff {x y : ℝ} (hxy : x ≤ y) : h y - h x ≤ (K : ℝ) * (y - x) := by
    by_cases hy : y ≤ b
    · rw [hleft y hy, hleft x (hxy.trans hy)]
      exact hLdiff hxy
    · by_cases hx : x ≤ b
      · rw [hright y (le_of_not_ge hy), hleft x hx]
        have h₁ := hLdiff hx
        rw [hLb] at h₁
        have h₂ := hfdiff (le_of_not_ge hy)
        linarith
      · rw [hright x (le_of_not_ge hx), hright y (le_of_not_ge hy)]
        exact hfdiff hxy
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with hxy | hyx
  · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
      abs_of_nonpos (sub_nonpos.mpr (hhm hxy)), neg_sub] using hhdiff hxy
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (hhm hyx))] using hhdiff hyx

private theorem exists_continuous_periodic_extension
    {h : ℝ → ℝ} (hc : Continuous h) (hm : Monotone h) (a : ℝ)
    (hp : h (a + 1) = h a + 1) :
    ∃ g : CircleDeg1Lift, Continuous g ∧ EqOn g h (Icc a (a + 1)) ∧
      (∀ K : ℝ≥0, LipschitzWith K h → LipschitzWith K g) := by
  obtain ⟨G, hGc, hGcc⟩ := AddConstMap.exists_continuous_extension_Icc a hc.continuousOn hp
  have hGp (x : ℝ) : G (x + 1) = G x + 1 := G.map_add_const' x
  have hGm : Monotone G := (AddConstMapClass.monotone_iff_Icc (f := G)
    (by norm_num : (0 : ℝ) < 1) a).mpr (by
      intro x hx y hy hxy
      rw [hGcc hx, hGcc hy]
      exact hm hxy)
  let g : CircleDeg1Lift := ⟨⟨G, hGm⟩, hGp⟩
  refine ⟨g, hGc, hGcc, ?_⟩
  intro K hK
  let H : AddConstMap ℝ ℝ 1 ((K : ℝ) - 1) :=
    ⟨fun x => (K : ℝ) * x - G x, fun x => by rw [hGp]; ring⟩
  have hHm : Monotone H := (AddConstMapClass.monotone_iff_Icc (f := H)
    (by norm_num : (0 : ℝ) < 1) a).mpr (by
      intro x hx y hy hxy
      change (K : ℝ) * x - G x ≤ (K : ℝ) * y - G y
      rw [hGcc hx, hGcc hy]
      have h := hK.dist_le_mul y x
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)] at h
      linarith)
  have hgd {x y : ℝ} (hxy : x ≤ y) : g y - g x ≤ (K : ℝ) * (y - x) := by
    have h := hHm hxy
    change (K : ℝ) * x - G x ≤ (K : ℝ) * y - G y at h
    change G y - G x ≤ (K : ℝ) * (y - x)
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with hxy | hyx
  · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
      abs_of_nonpos (sub_nonpos.mpr (g.monotone hxy)), neg_sub] using hgd hxy
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (g.monotone hyx))] using hgd hyx

theorem exists_continuous_affine_interpolation
    (f : CircleDeg1Lift) (hf : Continuous f) {a b : ℝ} (hab : a < b) (hba : b < a + 1) :
    ∃ g : CircleDeg1Lift, Continuous g ∧
      EqOn g f (⋃ k : ℤ, Ioo (a + k) (b + k))ᶜ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g (a + t * (b - a)) = (1 - t) * f a + t * f b) ∧
      LipschitzOnWith (Real.nnabs ((f b - f a) / (b - a))) g (Icc a b) ∧
      (∀ K : ℝ≥0, LipschitzWith K f → LipschitzWith K g) := by
  obtain ⟨h, hc, hm, hleft, hright, ha, hLip⟩ := exists_monotone_affine_patch f hf hab
  have hp : h (a + 1) = h a + 1 := by rw [hright _ hba.le, f.map_add_one, ha]
  obtain ⟨g, hgc, hgh, hgLip⟩ := exists_continuous_periodic_extension hc hm a hp
  have hformula {x : ℝ} (hx : x ∈ Icc a b) :
      g x = f a + ((f b - f a) / (b - a)) * (x - a) := by
    rw [hgh ⟨hx.1, hx.2.trans hba.le⟩, hleft x hx.2]
  refine ⟨g, hgc, ?_, ?_, ?_, fun K hK => hgLip K (hLip K hK)⟩
  · intro x hx
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0 : ℝ) < 1) x a
    have hk' : x - (k : ℝ) ∈ Ico a (a + 1) := by simpa only [zsmul_eq_mul, mul_one] using hk
    have hnot : x - (k : ℝ) ∉ Ioo a b := by
      intro hxk
      apply hx
      exact mem_iUnion.mpr ⟨k, by constructor <;> linarith [hxk.1, hxk.2]⟩
    have heq : h (x - (k : ℝ)) = f (x - (k : ℝ)) := by
      by_cases hxb : b ≤ x - (k : ℝ)
      · exact hright _ hxb
      · have hxa : x - (k : ℝ) = a := by
          by_contra hne
          exact hnot ⟨lt_of_le_of_ne hk'.1 (Ne.symm hne), lt_of_not_ge hxb⟩
        rw [hxa, ha]
    have hbase := (hgh (Ico_subset_Icc_self hk')).trans heq
    rw [g.map_sub_int, f.map_sub_int] at hbase
    linarith
  · intro t ht
    have hx : a + t * (b - a) ∈ Icc a b := by
      constructor <;> nlinarith [ht.1, ht.2]
    rw [hformula hx]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hformula hx, hformula hy, Real.dist_eq, Real.dist_eq]
    have heq : f a + ((f b - f a) / (b - a)) * (x - a) -
        (f a + ((f b - f a) / (b - a)) * (y - a)) =
        ((f b - f a) / (b - a)) * (x - y) := by ring
    rw [heq, abs_mul]
    rfl

end CircleDeg1Lift

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/MonotoneArc.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/LipschitzDistortion.lean ======
section


noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem LipschitzWith.addHaar_image_le {K : ℝ≥0} {f : E → E}
    (hf : LipschitzWith K f) (s : Set E) :
    μ (f '' s) ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * μ s := by
  let ν : Measure E := μH[Module.finrank ℝ E]
  have heq : μ = Measure.addHaarScalarFactor μ ν • ν :=
    Measure.isAddLeftInvariant_eq_smul μ ν
  have h := hf.hausdorffMeasure_image_le
    (show (0 : ℝ) ≤ Module.finrank ℝ E by positivity) s
  simp only [ENNReal.rpow_natCast] at h
  rw [heq, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  exact (mul_le_mul_right h _).trans_eq (mul_left_comm _ _ _)

theorem AntilipschitzWith.addHaar_preimage_le {K : ℝ≥0} {f : E → E}
    (hf : AntilipschitzWith K f) (s : Set E) :
    μ (f ⁻¹' s) ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * μ s := by
  let ν : Measure E := μH[Module.finrank ℝ E]
  have heq : μ = Measure.addHaarScalarFactor μ ν • ν :=
    Measure.isAddLeftInvariant_eq_smul μ ν
  have h := hf.hausdorffMeasure_preimage_le
    (show (0 : ℝ) ≤ Module.finrank ℝ E by positivity) s
  simp only [ENNReal.rpow_natCast] at h
  rw [heq, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  exact (mul_le_mul_right h _).trans_eq (mul_left_comm _ _ _)

theorem AntilipschitzWith.map_addHaar_le {K : ℝ≥0} {f : E → E}
    (hf : AntilipschitzWith K f) (hm : Measurable f) :
    μ.map f ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E • μ := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hm hs, Measure.smul_apply, smul_eq_mul]
  exact hf.addHaar_preimage_le μ s

theorem Homeomorph.setIntegral_comp_le_of_lipschitz_symm
    (e : E ≃ₜ E) {K : ℝ≥0} (he : LipschitzWith K e.symm)
    {s : Set E} (hs : MeasurableSet s) {f : E → ℝ}
    (hf : IntegrableOn f s μ) (hpos : 0 ≤ᵐ[μ.restrict s] f) :
    (∫ x in e ⁻¹' s, f (e x) ∂μ) ≤
      (K : ℝ) ^ Module.finrank ℝ E * ∫ x in s, f x ∂μ := by
  have ha : AntilipschitzWith K e := by
    intro x y
    simpa only [e.symm_apply_apply] using he (e x) (e y)
  have hm := ha.map_addHaar_le μ e.continuous.measurable
  have hmr : (μ.map e).restrict s ≤
      ((K : ℝ≥0∞) ^ Module.finrank ℝ E) • μ.restrict s := by
    simpa only [Measure.restrict_smul] using Measure.restrict_mono (Subset.refl s) hm
  have hi := integral_mono_measure hmr
    (Measure.ae_smul_measure hpos _) (hf.smul_measure (by finiteness))
  rw [Measure.restrict_map e.continuous.measurable hs,
    e.isClosedEmbedding.measurableEmbedding.integral_map] at hi
  simpa only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal] using hi

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/LipschitzDistortion.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Composition.lean ======
section


noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
theorem LipschitzWith.integrableOn_norm_fderiv_sq
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) {s : Set E} (hs : μ s ≠ ∞) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) s μ := by
  apply (integrableOn_const (C := (K : ℝ) ^ 2) hs).mono'
    ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) K.coe_nonneg).mpr
      (norm_fderiv_le_of_lipschitz ℝ hf)

theorem Homeomorph.integral_norm_fderiv_comp_sq_le
    (e : E ≃ₜ E) {L K : ℝ≥0} (he : LipschitzWith L e) (hei : LipschitzWith K e.symm)
    {f : E → F} {D : ℝ≥0} (hf : LipschitzWith D f)
    {s : Set E} (hs : MeasurableSet s) (hsμ : μ s ≠ ∞) :
    (∫ x in e ⁻¹' s, ‖fderiv ℝ (f ∘ e) x‖ ^ 2 ∂μ) ≤
      (L : ℝ) ^ 2 * (K : ℝ) ^ Module.finrank ℝ E *
        ∫ x in s, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have ha : AntilipschitzWith K e := by
    intro x y
    simpa only [e.symm_apply_apply] using hei (e x) (e y)
  have hq : QuasiMeasurePreserving e μ μ :=
    ⟨e.continuous.measurable.aemeasurable,
      Measure.absolutelyContinuous_of_le_smul (ha.map_addHaar_le μ e.continuous.measurable)⟩
  have hpre : μ (e ⁻¹' s) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (ha.addHaar_preimage_le μ s)
  have hif := hf.integrableOn_norm_fderiv_sq hsμ
  have hic := (hf.comp he).integrableOn_norm_fderiv_sq hpre
  have hip : IntegrableOn (fun x => ‖fderiv ℝ f (e x)‖ ^ 2) (e ⁻¹' s) μ := by
    have hm : AEStronglyMeasurable (fun x => ‖fderiv ℝ f (e x)‖ ^ 2)
        (μ.restrict (e ⁻¹' s)) := by
      have hm' := (((measurable_fderiv ℝ f).comp e.continuous.measurable).norm.pow_const 2)
      exact hm'.aestronglyMeasurable
    apply (integrableOn_const (C := (D : ℝ) ^ 2) hpre).mono'
      hm
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) D.coe_nonneg).mpr
        (norm_fderiv_le_of_lipschitz ℝ hf)
  have hpoint : ∀ᵐ x ∂μ,
      ‖fderiv ℝ (f ∘ e) x‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖fderiv ℝ f (e x)‖ ^ 2 := by
    filter_upwards [he.ae_differentiableAt, hq.ae hf.ae_differentiableAt] with x hx hfx
    rw [fderiv_comp x hfx hx]
    have hnorm : ‖(fderiv ℝ f (e x)).comp (fderiv ℝ e x)‖ ≤
        ‖fderiv ℝ f (e x)‖ * L :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ he) (norm_nonneg _))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) L.coe_nonneg)).mpr hnorm
    simpa only [mul_pow, mul_comm] using hsq
  have hfirst := integral_mono_ae hic (hip.const_mul ((L : ℝ) ^ 2))
    (ae_restrict_of_ae hpoint)
  rw [integral_const_mul] at hfirst
  have hsecond := e.setIntegral_comp_le_of_lipschitz_symm μ hei hs hif
    (Filter.Eventually.of_forall fun x => sq_nonneg (‖fderiv ℝ f x‖))
  exact hfirst.trans ((mul_le_mul_of_nonneg_left hsecond (sq_nonneg (L : ℝ))).trans_eq
    (mul_assoc _ _ _).symm)

section Complex

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem ContinuousLinearMap.norm_sq_le_norm_one_sq_add_norm_I_sq (A : ℂ →L[ℝ] G) :
    ‖A‖ ^ 2 ≤ ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2 := by
  let S := ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnorm : ‖A‖ ≤ Real.sqrt S := by
    apply A.opNorm_le_bound (Real.sqrt_nonneg S)
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
    have hAz : ‖A z‖ ≤ |z.re| * ‖A 1‖ + |z.im| * ‖A Complex.I‖ := by
      have heq := congrArg A hz
      rw [map_add, map_smul, map_smul] at heq
      rw [heq]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le (z.re • A 1) (z.im • A Complex.I)
    have hzsq : |z.re| ^ 2 + |z.im| ^ 2 = ‖z‖ ^ 2 := by
      rw [sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hprod : (|z.re| * ‖A 1‖ + |z.im| * ‖A Complex.I‖) ^ 2 ≤
        (Real.sqrt S * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS, ← hzsq]
      dsimp only [S]
      nlinarith [sq_nonneg (|z.re| * ‖A Complex.I‖ - |z.im| * ‖A 1‖)]
    exact hAz.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp hprod)
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg S)).mpr hnorm |>.trans_eq
    (Real.sq_sqrt hS)

private theorem plane_energy_le_norm_sq (A : ℂ →L[ℝ] G) :
    (‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2) / 2 ≤ ‖A‖ ^ 2 := by
  have h1 : ‖A 1‖ ≤ ‖A‖ := by simpa using A.le_opNorm (1 : ℂ)
  have hI : ‖A Complex.I‖ ≤ ‖A‖ := by simpa using A.le_opNorm Complex.I
  have hs1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
  have hsI := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hI
  linarith

variable [FiniteDimensional ℝ G]

private theorem integrable_plane_energy {f : ℂ → G} {D : ℝ≥0} (hf : LipschitzWith D f)
    {s : Set ℂ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun x => (‖fderiv ℝ f x 1‖ ^ 2 +
      ‖fderiv ℝ f x Complex.I‖ ^ 2) / 2) s := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  apply (hf.integrableOn_norm_fderiv_sq hs).mono'
  · have h1 : Measurable (fun x => fderiv ℝ f x 1) :=
      (ContinuousLinearMap.apply ℝ G (1 : ℂ)).continuous.measurable.comp (measurable_fderiv ℝ f)
    have hI : Measurable (fun x => fderiv ℝ f x Complex.I) :=
      (ContinuousLinearMap.apply ℝ G Complex.I).continuous.measurable.comp
        (measurable_fderiv ℝ f)
    exact ((h1.norm.pow_const 2).add (hI.norm.pow_const 2)).div_const
      2 |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact plane_energy_le_norm_sq _

theorem Homeomorph.integral_plane_dirichlet_energy_comp_le
    (e : ℂ ≃ₜ ℂ) {L K : ℝ≥0} (he : LipschitzWith L e) (hei : LipschitzWith K e.symm)
    {f : ℂ → G} {D : ℝ≥0} (hf : LipschitzWith D f)
    {s : Set ℂ} (hs : MeasurableSet s) (hsμ : volume s ≠ ∞) :
    (∫ x in e ⁻¹' s, (‖fderiv ℝ (f ∘ e) x 1‖ ^ 2 +
      ‖fderiv ℝ (f ∘ e) x Complex.I‖ ^ 2) / 2) ≤
      2 * (L : ℝ) ^ 2 * (K : ℝ) ^ 2 *
        ∫ x in s, (‖fderiv ℝ f x 1‖ ^ 2 + ‖fderiv ℝ f x Complex.I‖ ^ 2) / 2 := by
  have ha : AntilipschitzWith K e := by
    intro x y
    simpa only [e.symm_apply_apply] using hei (e x) (e y)
  have hpre : volume (e ⁻¹' s) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (ha.addHaar_preimage_le volume s)
  have hfirst := integral_mono_ae (integrable_plane_energy (hf.comp he) hpre)
    ((hf.comp he).integrableOn_norm_fderiv_sq hpre)
    (Filter.Eventually.of_forall fun x => plane_energy_le_norm_sq (fderiv ℝ (f ∘ e) x))
  have hsecond := e.integral_norm_fderiv_comp_sq_le he hei hf hs hsμ
  rw [Complex.finrank_real_complex] at hsecond
  have hthird : (∫ x in s, ‖fderiv ℝ f x‖ ^ 2) ≤
      2 * ∫ x in s, (‖fderiv ℝ f x 1‖ ^ 2 + ‖fderiv ℝ f x Complex.I‖ ^ 2) / 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hf.integrableOn_norm_fderiv_sq hsμ)
      ((integrable_plane_energy hf hsμ).const_mul 2)
    exact Filter.Eventually.of_forall fun x => by
      have h := (fderiv ℝ f x).norm_sq_le_norm_one_sq_add_norm_I_sq
      linarith
  have h := hfirst.trans (hsecond.trans
    (mul_le_mul_of_nonneg_left hthird (by positivity)))
  nlinarith only [h]

end Complex

end

noncomputable section

open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology

section Postcomposition

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

private theorem integrable_plane_energy_of_lipschitz
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {u : ℂ → Y} {K : ℝ≥0} (hu : LipschitzWith K u)
    {s : Set ℂ} (hs : volume s ≠ (∞ : ℝ≥0∞)) :
    IntegrableOn (fun x => (‖fderiv ℝ u x 1‖ ^ 2 +
      ‖fderiv ℝ u x Complex.I‖ ^ 2) / 2) s := by
  borelize Y
  have h1 : IntegrableOn (fun x => ‖fderiv ℝ u x 1‖ ^ 2) s := by
    apply (hu.integrableOn_norm_fderiv_sq hs).mono'
      ((measurable_fderiv_apply_const ℝ u 1).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (fderiv ℝ u x).le_opNorm 1) 2
  have hI : IntegrableOn (fun x => ‖fderiv ℝ u x Complex.I‖ ^ 2) s := by
    apply (hu.integrableOn_norm_fderiv_sq hs).mono'
      ((measurable_fderiv_apply_const ℝ u Complex.I).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa using (fderiv ℝ u x).le_opNorm Complex.I) 2
  exact (h1.add hI).div_const 2

theorem Differentiable.integral_plane_dirichlet_energy_comp_le
    {T : F → G} (hT : Differentiable ℝ T) {L : ℝ≥0}
    (hL : ∀ y, ‖fderiv ℝ T y‖ ≤ L) {f : ℂ → F} {D : ℝ≥0}
    (hf : LipschitzWith D f) {s : Set ℂ} (hs : volume s ≠ (∞ : ℝ≥0∞)) :
    (∫ x in s, (‖fderiv ℝ (T ∘ f) x 1‖ ^ 2 +
      ‖fderiv ℝ (T ∘ f) x Complex.I‖ ^ 2) / 2) ≤
      (L : ℝ) ^ 2 * ∫ x in s,
        (‖fderiv ℝ f x 1‖ ^ 2 + ‖fderiv ℝ f x Complex.I‖ ^ 2) / 2 := by
  have hLip : LipschitzWith L T :=
    lipschitzWith_of_nnnorm_fderiv_le hT hL
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_plane_energy_of_lipschitz (hLip.comp hf) hs)
    ((integrable_plane_energy_of_lipschitz hf hs).const_mul ((L : ℝ) ^ 2))
  filter_upwards [ae_restrict_of_ae (s := s) hf.ae_differentiableAt] with x hx
  rw [fderiv_comp x (hT (f x)) hx]
  have hdir (v : ℂ) :
      ‖fderiv ℝ T (f x) (fderiv ℝ f x v)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖fderiv ℝ f x v‖ ^ 2 := by
    have h := ((fderiv ℝ T (f x)).le_opNorm (fderiv ℝ f x v)).trans
      (mul_le_mul_of_nonneg_right (hL (f x)) (norm_nonneg _))
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _))).mpr h
  have h1 := hdir 1
  have hI := hdir Complex.I
  simp only [ContinuousLinearMap.comp_apply]
  nlinarith

end Postcomposition

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Composition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/LoopCone.lean ======
section


noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

private theorem integral_Icc_comp_circle_parameter (g : ℝ → ℝ) :
    (∫ θ in Icc (-Real.pi) Real.pi, g θ) =
      (2 * Real.pi) * ∫ t in Icc (0 : ℝ) 1, g (2 * Real.pi * t - Real.pi) := by
  have h := intervalIntegral.smul_integral_comp_mul_sub (a := 0) (b := 1)
    g (2 * Real.pi) Real.pi
  have hπ : 2 * Real.pi * 1 - Real.pi = Real.pi := by ring
  simp only [mul_zero, zero_sub, hπ, smul_eq_mul] at h
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  exact h.symm

private theorem integral_unitDisk_eq_polar (f : ℂ → ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, f z) =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi, p.1 * f (Complex.polarCoord.symm p) := by
  let A := Metric.closedBall (0 : ℂ) 1
  let B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hA : MeasurableSet A := measurableSet_closedBall
  have hB : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  rw [← integral_indicator hA, ← Complex.integral_comp_polarCoord_symm]
  have heq : (∫ p in polarCoord.target, p.1 • A.indicator f (Complex.polarCoord.symm p)) =
      ∫ p in polarCoord.target, B.indicator
        (fun p => p.1 * f (Complex.polarCoord.symm p)) p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have hmem : Complex.polarCoord.symm p ∈ A ↔ p ∈ B := by
      simp [A, B, abs_of_pos hp0, hp0.le]
    by_cases h : p ∈ B
    · simp only [indicator_of_mem (hmem.mpr h), indicator_of_mem h, smul_eq_mul]
    · simp only [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h, smul_zero]
  rw [heq, setIntegral_indicator hB]
  have hset : polarCoord.target ∩ B = Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [polarCoord_target, B, mem_inter_iff, mem_prod, mem_Ioi, mem_Icc,
      mem_univ, and_true, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨hp, hθ⟩, hρ⟩
      exact ⟨⟨hp, hρ.2⟩, hθ⟩
    · rintro ⟨hρ, hθ⟩
      exact ⟨⟨hρ.1, hθ⟩, hρ.1.le, hρ.2⟩
  rw [hset]
  exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioo_ae_eq_Icc)

private theorem integral_unitDisk_eq_normalized_polar_of_bounded
    {f : ℂ → ℝ} (hf : Measurable f) {B : ℝ}
    (hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖f z‖ ≤ B) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, f z) =
      (2 * Real.pi) * ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        p.1 * f (Complex.polarCoord.symm (p.1, 2 * Real.pi * p.2 - Real.pi)) := by
  have hi {s : Set ℝ} (hs : IsCompact s) (θ : ℝ × ℝ → ℝ) (hθ : Measurable θ) :
      IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm (p.1, θ p)))
        (Icc (0 : ℝ) 1 ×ˢ s) := by
    have hp : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm (p.1, θ p)) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    have hm := measurable_fst.mul (hf.comp hp)
    apply IntegrableOn.of_bound ((isCompact_Icc.prod hs).measure_lt_top)
      hm.aestronglyMeasurable (max B 0)
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod hs.measurableSet)] with p hp
    have hn : ‖Complex.polarCoord.symm (p.1, θ p)‖ ≤ 1 := by
      simpa only [Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1] using hp.1.2
    change ‖p.1 * f (Complex.polarCoord.symm (p.1, θ p))‖ ≤ max B 0
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
    exact (mul_le_mul hp.1.2 (hbound _ (Metric.mem_closedBall.mpr
      (by simpa only [dist_zero_right] using hn))) (norm_nonneg _) zero_le_one).trans
        (by simp)
  rw [integral_unitDisk_eq_polar]
  have hraw := hi (s := Icc (-Real.pi) Real.pi) isCompact_Icc Prod.snd measurable_snd
  have hnorm := hi (s := Icc (0 : ℝ) 1) isCompact_Icc
    (fun p => 2 * Real.pi * p.2 - Real.pi) (by fun_prop)
  rw [Measure.volume_eq_prod] at ⊢ hraw hnorm
  rw [setIntegral_prod _ hraw, setIntegral_prod _ hnorm]
  simp_rw [integral_const_mul, integral_Icc_comp_circle_parameter]
  rw [← integral_const_mul]
  congr 1
  funext ρ
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem integral_energy_periodicLoopCone_le
    (p : F) {a : ℝ → F} {K : ℝ≥0} (ha : Function.Periodic a 1) (hLip : LipschitzWith K a) :
    (∫ z in Metric.closedBall (0 : ℂ) 1,
      (‖fderiv ℝ (periodicLoopCone p ha) z 1‖ ^ 2 +
        ‖fderiv ℝ (periodicLoopCone p ha) z Complex.I‖ ^ 2) / 2) ≤
      (Real.pi / 2) * (∫ t in Icc (0 : ℝ) 1, ‖a t - p‖ ^ 2) +
        (1 / (8 * Real.pi)) * (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2) := by
  borelize F
  let g := periodicLoopCone p ha
  let e (z : ℂ) := (‖fderiv ℝ g z 1‖ ^ 2 + ‖fderiv ℝ g z Complex.I‖ ^ 2) / 2
  let q (t : ℝ) := (‖a t - p‖ ^ 2 + ‖deriv a t‖ ^ 2 / (2 * Real.pi) ^ 2) / 2
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  obtain ⟨C, hC⟩ := exists_lipschitzWith_periodicLoopCone p ha hLip
  have hemeas : Measurable e :=
    (((measurable_fderiv_apply_const ℝ g 1).norm.pow_const 2).add
      ((measurable_fderiv_apply_const ℝ g Complex.I).norm.pow_const 2)).div_const 2
  have heb (z : ℂ) : ‖e z‖ ≤ (C : ℝ) ^ 2 := by
    have h₁ := (fderiv ℝ g z).le_opNorm (1 : ℂ)
    have h₂ := (fderiv ℝ g z).le_opNorm Complex.I
    rw [norm_one, mul_one] at h₁
    rw [Complex.norm_I, mul_one] at h₂
    have hD := norm_fderiv_le_of_lipschitz ℝ hC (x₀ := z)
    have hs₁ := pow_le_pow_left₀ (norm_nonneg _) (h₁.trans hD) 2
    have hs₂ := pow_le_pow_left₀ (norm_nonneg _) (h₂.trans hD) 2
    rw [Real.norm_of_nonneg (by dsimp [e]; positivity)]
    dsimp [e]
    nlinarith
  have hval : Integrable (fun t => ‖a t - p‖ ^ 2) μ :=
    ((hLip.continuous.sub continuous_const).norm.pow 2).integrableOn_Icc
  have hdm : MemLp (deriv a) 2 μ :=
    MemLp.of_bound (measurable_deriv a).aestronglyMeasurable K
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hLip)
  have hdv : Integrable (fun t => ‖deriv a t‖ ^ 2) μ := hdm.norm.integrable_sq
  have hqi : Integrable q μ := ((hval.add (hdv.div_const _)).div_const 2)
  have hradi : Integrable (fun t : ℝ => t) μ := continuous_id.integrableOn_Icc
  have hright : Integrable (fun z : ℝ × ℝ => z.1 * q z.2) (μ.prod μ) := hradi.mul_prod hqi
  let w (z : ℝ × ℝ) := z.1 * e
    (Complex.polarCoord.symm (z.1, 2 * Real.pi * z.2 - Real.pi))
  have hwmeas : Measurable w := by
    apply measurable_fst.mul
    apply hemeas.comp
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hw : Integrable w (μ.prod μ) := by
    apply Integrable.of_bound hwmeas.aestronglyMeasurable ((C : ℝ) ^ 2)
    have hx : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ∈ Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hx] with z hz
    dsimp only [w]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact (mul_le_mul hz.2 (heb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hrad : ∀ᵐ z ∂μ.prod μ, 0 < z.1 := by
    apply Measure.quasiMeasurePreserving_fst.ae
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 < t
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ht.1
  have had : ∀ᵐ z ∂μ.prod μ, DifferentiableAt ℝ a z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hLip.ae_differentiableAt_real)
  have hbound : ∀ᵐ z ∂μ.prod μ, w z ≤ z.1 * q z.2 := by
    filter_upwards [hrad, had] with z hz hza
    have hp := normalized_polar_fderiv_energy_le g hz
    have hc := fderiv_periodicLoopCone_normalized_polar p ha hz hza
    rw [hc.1, hc.2, norm_smul, Real.norm_eq_abs, abs_of_pos hz, mul_pow] at hp
    change z.1 * e _ ≤ z.1 * q z.2
    dsimp only [e, q]
    convert hp using 1 <;> field_simp [hz.ne', Real.pi_ne_zero]
  have hineq := integral_mono_ae hw hright hbound
  have heq := integral_unitDisk_eq_normalized_polar_of_bounded hemeas (fun z _ => heb z)
  change (∫ z in Metric.closedBall (0 : ℂ) 1, e z) ≤ _
  rw [heq, Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply (mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 2 * Real.pi)).trans_eq
  rw [integral_prod _ hright]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]
  have hrint : (∫ t, t ∂μ) = 1 / 2 := by
    change (∫ t in Icc (0 : ℝ) 1, t) = 1 / 2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      integral_id]
    norm_num
  rw [hrint]
  dsimp only [q]
  rw [integral_div, integral_add hval (hdv.div_const _), integral_div]
  field_simp
  ring

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/LoopCone.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Interpolation/BoundaryCap.lean ======
section


noncomputable section

open Set Metric
open scoped NNReal

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace F]

theorem lipschitzOnWith_piecewise_closedBall
    {S : Set E} (hS : Convex ℝ S) (c : E) (r : ℝ)
    {u q : E → F} {Ku Kq : ℝ≥0}
    (hu : LipschitzOnWith Ku u S) (hq : LipschitzOnWith Kq q S)
    (hglue : EqOn q u (S ∩ sphere c r)) :
    LipschitzOnWith (max Kq Ku) (fun z => if dist z c ≤ r then q z else u z) S := by
  let f : E → F := fun z => if dist z c ≤ r then q z else u z
  have hfinner (z : E) (hz : dist z c ≤ r) : f z = q z := ite_eq_left hz
  have hfouter (z : E) (hzS : z ∈ S) (hz : r ≤ dist z c) : f z = u z := by
    by_cases hi : dist z c ≤ r
    · rw [hfinner z hi]
      exact hglue ⟨hzS, le_antisymm hi hz⟩
    · exact ite_eq_right hi
  have htranslated : LipschitzOnWith (max Kq Ku) (fun z => f (c + z))
      ((fun z => c + z) ⁻¹' S) := by
    apply lipschitzOnWith_of_radial_pieces (r := r) (hS.translate_preimage_right c)
    · intro z hz w hw
      change edist (f (c + z)) (f (c + w)) ≤ _
      rw [hfinner (c + z)
          (by simpa only [dist_eq_norm, add_sub_cancel_left] using (show ‖z‖ ≤ r from hz.2)),
        hfinner (c + w)
          (by simpa only [dist_eq_norm, add_sub_cancel_left] using (show ‖w‖ ≤ r from hw.2))]
      have h := (hq.weaken (le_max_left Kq Ku)) hz.1 hw.1
      simpa only [edist_dist, dist_add_left] using h
    · intro z hz w hw
      change edist (f (c + z)) (f (c + w)) ≤ _
      rw [hfouter (c + z) hz.1
          (by simpa only [dist_eq_norm, add_sub_cancel_left] using (show r ≤ ‖z‖ from hz.2)),
        hfouter (c + w) hw.1
          (by simpa only [dist_eq_norm, add_sub_cancel_left] using (show r ≤ ‖w‖ from hw.2))]
      have h := (hu.weaken (le_max_right Kq Ku)) hz.1 hw.1
      simpa only [edist_dist, dist_add_left] using h
  intro z hz w hw
  have h := htranslated (x := z - c)
    (by simpa only [mem_preimage, add_sub_cancel] using hz) (y := w - c)
    (by simpa only [mem_preimage, add_sub_cancel] using hw)
  simpa only [add_sub_cancel, edist_dist, dist_eq_norm, sub_sub_sub_cancel_right, f] using h

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Metric
open scoped NNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*}

def attachBoundaryCap (u q : ℂ → F) (ρ : ℝ) (z : ℂ) : F :=
  if ‖z + 1‖ ≤ ρ then q z else u z

theorem attachBoundaryCap_inner (u q : ℂ → F) (ρ : ℝ) {z : ℂ}
    (hz : ‖z + 1‖ ≤ ρ) : attachBoundaryCap u q ρ z = q z := ite_eq_left hz

theorem attachBoundaryCap_outside (u q : ℂ → F) (ρ : ℝ) {z : ℂ}
    (hz : ρ < ‖z + 1‖) : attachBoundaryCap u q ρ z = u z :=
  ite_eq_right (not_le.mpr hz)

theorem attachBoundaryCap_on_lens (u q : ℂ → F) (ρ : ℝ) :
    EqOn (attachBoundaryCap u q ρ) q (boundaryLens ρ) := by
  intro z hz
  exact attachBoundaryCap_inner u q ρ
    (by simpa only [mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hz.1)

theorem attachBoundaryCap_outer (u q : ℂ → F) (ρ : ℝ)
    (hglue : EqOn q u (closedBall (0 : ℂ) 1 ∩ sphere (-1) ρ))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hρz : ρ ≤ ‖z + 1‖) :
    attachBoundaryCap u q ρ z = u z := by
  by_cases hi : ‖z + 1‖ ≤ ρ
  · rw [attachBoundaryCap_inner u q ρ hi]
    apply hglue
    refine ⟨hz, ?_⟩
    simpa only [mem_sphere, dist_eq_norm, sub_neg_eq_add] using le_antisymm hi hρz
  · exact ite_eq_right hi

theorem attachBoundaryCap_boundary (u q : ℂ → F) (ρ : ℝ) (z : Circle) :
    attachBoundaryCap u q ρ z = if ‖(z : ℂ) + 1‖ ≤ ρ then q z else u z := rfl

theorem attachBoundaryCap_boundary_complement (u q : ℂ → F) (ρ : ℝ)
    (hglue : EqOn q u (closedBall (0 : ℂ) 1 ∩ sphere (-1) ρ))
    {z : Circle} (hz : ρ ≤ ‖(z : ℂ) + 1‖) : attachBoundaryCap u q ρ z = u z :=
  attachBoundaryCap_outer u q ρ hglue
    (by simp only [mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]) hz

theorem attachBoundaryCap_lipschitzOn [PseudoEMetricSpace F]
    {u q : ℂ → F} {ρ : ℝ} {Ku Kq : ℝ≥0}
    (hu : LipschitzOnWith Ku u (closedBall (0 : ℂ) 1))
    (hq : LipschitzOnWith Kq q (closedBall (0 : ℂ) 1))
    (hglue : EqOn q u (closedBall (0 : ℂ) 1 ∩ sphere (-1) ρ)) :
    LipschitzOnWith (max Kq Ku) (attachBoundaryCap u q ρ) (closedBall (0 : ℂ) 1) := by
  change LipschitzOnWith (max Kq Ku) (fun z : ℂ => if ‖z + 1‖ ≤ ρ then q z else u z) _
  simpa only [dist_eq_norm, sub_neg_eq_add] using
    lipschitzOnWith_piecewise_closedBall (convex_closedBall (0 : ℂ) 1) (-1) ρ hu hq hglue

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def quadraticPlaneEnergyDensity
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (z : ℂ) : ℝ :=
  (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
    A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2

private theorem quadraticPlaneEnergyDensity_congr
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) {f g : ℂ → F} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) :
    quadraticPlaneEnergyDensity A f z = quadraticPlaneEnergyDensity A g z := by
  unfold quadraticPlaneEnergyDensity
  rw [h.fderiv_eq, h.eq_of_nhds]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem attachBoundaryCap_eventuallyEq_inner
    (u q : ℂ → F) (ρ : ℝ) {z : ℂ} (hz : ‖z + 1‖ < ρ) :
    attachBoundaryCap u q ρ =ᶠ[𝓝 z] q := by
  have hc : Continuous (fun w : ℂ => ‖w + 1‖) := by fun_prop
  filter_upwards [(hc.tendsto z) (isOpen_Iio.mem_nhds hz)] with w hw
  exact attachBoundaryCap_inner u q ρ hw.le

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem attachBoundaryCap_eventuallyEq_outer
    (u q : ℂ → F) (ρ : ℝ) {z : ℂ} (hz : ρ < ‖z + 1‖) :
    attachBoundaryCap u q ρ =ᶠ[𝓝 z] u := by
  have hc : Continuous (fun w : ℂ => ‖w + 1‖) := by fun_prop
  filter_upwards [(hc.tendsto z) (isOpen_Ioi.mem_nhds hz)] with w hw
  exact attachBoundaryCap_outside u q ρ hw

theorem integral_quadratic_fderiv_attachBoundaryCap
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (u q : ℂ → F) (ρ : ℝ)
    (hg : IntegrableOn (fun z =>
      (A (attachBoundaryCap u q ρ z)
          (fderiv ℝ (attachBoundaryCap u q ρ) z 1)
          (fderiv ℝ (attachBoundaryCap u q ρ) z 1) +
        A (attachBoundaryCap u q ρ z)
          (fderiv ℝ (attachBoundaryCap u q ρ) z Complex.I)
          (fderiv ℝ (attachBoundaryCap u q ρ) z Complex.I)) / 2)
      (closedBall (0 : ℂ) 1)) :
    let e : (ℂ → F) → ℂ → ℝ := fun f z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
    (∫ z in closedBall (0 : ℂ) 1, e (attachBoundaryCap u q ρ) z) =
      (∫ z in boundaryLens ρ, e q z) +
        ∫ z in closedBall (0 : ℂ) 1 \ closedBall (-1) ρ, e u z := by
  let e : (ℂ → F) → ℂ → ℝ := quadraticPlaneEnergyDensity A
  let g := attachBoundaryCap u q ρ
  change (∫ z in closedBall (0 : ℂ) 1, e g z) =
    (∫ z in boundaryLens ρ, e q z) +
      ∫ z in closedBall (0 : ℂ) 1 \ closedBall (-1) ρ, e u z
  have hin : ∀ᵐ z ∂volume.restrict (boundaryLens ρ), z ∈ ball (-1 : ℂ) ρ := by
    have h := ae_mem_ball_of_measure_sphere_eq_zero
      (Measure.addHaar_sphere volume (-1 : ℂ) ρ)
    exact h.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
  have hinner : (∫ z in boundaryLens ρ, e g z) = ∫ z in boundaryLens ρ, e q z := by
    apply integral_congr_ae
    filter_upwards [hin] with z hz
    apply quadraticPlaneEnergyDensity_congr
    exact attachBoundaryCap_eventuallyEq_inner u q ρ
      (by simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add] using hz)
  have houter : (∫ z in closedBall (0 : ℂ) 1 \ closedBall (-1) ρ, e g z) =
      ∫ z in closedBall (0 : ℂ) 1 \ closedBall (-1) ρ, e u z := by
    apply setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_closedBall)
    intro z hz
    apply quadraticPlaneEnergyDensity_congr
    exact attachBoundaryCap_eventuallyEq_outer u q ρ
      (lt_of_not_ge (by simpa only [mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hz.2))
  have hsplit := integral_inter_add_sdiff (t := closedBall (-1 : ℂ) ρ)
    measurableSet_closedBall hg
  change (∫ z in closedBall (0 : ℂ) 1 ∩ closedBall (-1) ρ, e g z) +
    (∫ z in closedBall (0 : ℂ) 1 \ closedBall (-1) ρ, e g z) =
      ∫ z in closedBall (0 : ℂ) 1, e g z at hsplit
  rw [inter_comm] at hsplit
  change (∫ z in boundaryLens ρ, e g z) +
    (∫ z in closedBall (0 : ℂ) 1 \ closedBall (-1) ρ, e g z) =
      ∫ z in closedBall (0 : ℂ) 1, e g z at hsplit
  rw [hinner, houter] at hsplit
  exact hsplit.symm

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Interpolation/BoundaryCap.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryLensEnergy.lean ======
section


noncomputable section

open Set MeasureTheory Metric
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem exists_boundaryLens_homeomorph_energy_bound {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ e : ℂ ≃ₜ ℂ,
      (∀ z, e z = boundaryLensCenter ρ +
        ρ • gaugeRescale (ball (0 : ℂ) 1) (normalizedBoundaryLens ρ) z) ∧
      LipschitzWith (Real.toNNReal (12 * ρ)) e ∧
      LipschitzWith (Real.toNNReal (12 / ρ)) e.symm ∧
      e '' closedBall (0 : ℂ) 1 = boundaryLens ρ ∧
      e '' sphere (0 : ℂ) 1 = frontier (boundaryLens ρ) ∧
      ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (f : ℂ → F) (D : ℝ≥0), LipschitzWith D f →
        ((∫ z in boundaryLens ρ, ‖fderiv ℝ (f ∘ e.symm) z‖ ^ 2) ≤
          (12 : ℝ) ^ 4 * ∫ z in closedBall (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2) ∧
        ((∫ z in boundaryLens ρ, (‖fderiv ℝ (f ∘ e.symm) z 1‖ ^ 2 +
          ‖fderiv ℝ (f ∘ e.symm) z Complex.I‖ ^ 2) / 2) ≤
          2 * (12 : ℝ) ^ 4 * ∫ z in closedBall (0 : ℂ) 1,
            (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) / 2) := by
  obtain ⟨e, heq, he, hei, hset, hboundary⟩ :=
    exists_boundaryLens_bilipschitz_homeomorph hρ hρ1
  refine ⟨e, heq, he, hei, hset, hboundary, ?_⟩
  intro F _ _ _ f D hf
  have hs : e.symm ⁻¹' closedBall (0 : ℂ) 1 = boundaryLens ρ := by
    rw [← hset]
    ext z
    constructor
    · intro hz
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_preimage, e.symm_apply_apply] using hx
  have hconst : ((Real.toNNReal (12 / ρ) : ℝ≥0) : ℝ) ^ 2 *
      ((Real.toNNReal (12 * ρ) : ℝ≥0) : ℝ) ^ 2 = (12 : ℝ) ^ 4 := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    field_simp
  constructor
  · have h := e.symm.integral_norm_fderiv_comp_sq_le (μ := volume) hei he hf
      measurableSet_closedBall (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    simpa only [hs, Complex.finrank_real_complex, hconst] using h
  · have h := e.symm.integral_plane_dirichlet_energy_comp_le hei he hf
      measurableSet_closedBall (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    rw [hs] at h
    have hc : 2 * ((Real.toNNReal (12 / ρ) : ℝ≥0) : ℝ) ^ 2 *
        ((Real.toNNReal (12 * ρ) : ℝ≥0) : ℝ) ^ 2 = 2 * (12 : ℝ) ^ 4 := by
      rw [mul_assoc, hconst]
    simpa only [hc] using h

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter Metric
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology



namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_retracted_periodicLoopCone_boundaryLens_filling
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {K U : Set F} (p : F) (hp : p ∈ K) {ε : ℝ}
    (hεU : closedBall p ε ⊆ U) {a : ℝ → F} {La : ℝ≥0}
    (ha : Function.Periodic a 1) (hLip : LipschitzWith La a)
    (haK : ∀ t, a t ∈ K) (haε : ∀ t, ‖a t - p‖ ≤ ε)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U K)
    (hfix : ∀ y ∈ K, T y = y) :
    ∃ e : ℂ ≃ₜ ℂ,
      (∀ z, e z = boundaryLensCenter ρ +
        ρ • gaugeRescale (ball (0 : ℂ) 1) (normalizedBoundaryLens ρ) z) ∧
      LipschitzWith (Real.toNNReal (12 * ρ)) e ∧
      LipschitzWith (Real.toNNReal (12 / ρ)) e.symm ∧
      e '' closedBall (0 : ℂ) 1 = boundaryLens ρ ∧
      e '' sphere (0 : ℂ) 1 = frontier (boundaryLens ρ) ∧
      let q : ℂ → F := T ∘ periodicLoopCone p ha ∘ e.symm
      LipschitzWith (LT * (2 * La + Real.toNNReal ε) * Real.toNNReal (12 / ρ)) q ∧
      MapsTo q (boundaryLens ρ) K ∧ q (e 0) = p ∧
      (∀ t, q (e (circleMap 0 1 (2 * Real.pi * t - Real.pi))) = a t) ∧
      (∫ z in boundaryLens ρ, (‖fderiv ℝ q z 1‖ ^ 2 +
        ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤
        2 * (12 : ℝ) ^ 4 * (LT : ℝ) ^ 2 *
          ((Real.pi / 2) * (∫ t in Icc (0 : ℝ) 1, ‖a t - p‖ ^ 2) +
            (1 / (8 * Real.pi)) * (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2)) := by
  have hε : 0 ≤ ε := (norm_nonneg (a 0 - p)).trans (haε 0)
  have hcircle (z : Circle) : periodicCircleMap ha z ∈ K ∧
      ‖periodicCircleMap ha z - p‖ ≤ ε := by
    let ξ : loopCircle := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z +
      ((1 / 2 : ℝ) : loopCircle)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ξ
    change ha.lift ξ ∈ K ∧ ‖ha.lift ξ - p‖ ≤ ε
    rw [← ht, Function.Periodic.lift_coe]
    exact ⟨haK t, haε t⟩
  have hcone : LipschitzWith (2 * La + Real.toNNReal ε) (periodicLoopCone p ha) :=
    radialCone_lipschitz (periodicCircleMap_lipschitz ha hLip)
      (fun z => (hcircle z).2.trans (Real.le_coe_toNNReal ε))
  have hconeU : MapsTo (periodicLoopCone p ha) (closedBall (0 : ℂ) 1) U := by
    intro z hz
    apply hεU
    rw [mem_closedBall, dist_eq_norm]
    change ‖(p + ‖z‖ • (periodicCircleMap ha (radialDirection z) - p)) - p‖ ≤ ε
    rw [add_sub_cancel_left, norm_smul, norm_norm]
    have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    exact (mul_le_mul_of_nonneg_left (hcircle _).2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz1 hε)
  have hTLip : LipschitzWith LT T :=
    lipschitzWith_of_nnnorm_fderiv_le hT hLT
  obtain ⟨e, heq, he, hei, himage, hboundary, henergy⟩ :=
    exists_boundaryLens_homeomorph_energy_bound hρ hρ1
  let q : ℂ → F := T ∘ periodicLoopCone p ha ∘ e.symm
  refine ⟨e, heq, he, hei, himage, hboundary, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hTLip.comp hcone).comp hei
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (himage.symm ▸ hz)
    exact hmap (by simpa only [Function.comp_apply, e.symm_apply_apply] using hconeU hy)
  · change T (periodicLoopCone p ha (e.symm (e 0))) = p
    rw [e.symm_apply_apply]
    exact (congrArg T (radialCone_zero p (periodicCircleMap ha))).trans (hfix p hp)
  · intro t
    change T (periodicLoopCone p ha (e.symm (e _))) = a t
    rw [e.symm_apply_apply, periodicLoopCone_boundary]
    exact hfix _ (haK t)
  · have htrans := (henergy F (T ∘ periodicLoopCone p ha) _ (hTLip.comp hcone)).2
    have hpost := hT.integral_plane_dirichlet_energy_comp_le hLT hcone
      (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    have hbase := integral_energy_periodicLoopCone_le p ha hLip
    have h := htrans.trans ((mul_le_mul_of_nonneg_left
      (hpost.trans (mul_le_mul_of_nonneg_left hbase (sq_nonneg (LT : ℝ))))) (by positivity))
    change (∫ z in boundaryLens ρ, (‖fderiv ℝ q z 1‖ ^ 2 +
      ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤ _
    simpa only [q, Function.comp_assoc, mul_assoc] using h

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter Metric
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem retracted_periodicLoopCone_homeomorph_filling
    (e : ℂ ≃ₜ ℂ) {A B : ℝ≥0} (he : LipschitzWith A e) (hei : LipschitzWith B e.symm)
    {K U : Set F} (p : F) (hp : p ∈ K) {ε : ℝ}
    (hεU : closedBall p ε ⊆ U) {a : ℝ → F} {La : ℝ≥0}
    (ha : Function.Periodic a 1) (hLip : LipschitzWith La a)
    (haK : ∀ t, a t ∈ K) (haε : ∀ t, ‖a t - p‖ ≤ ε)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U K)
    (hfix : ∀ y ∈ K, T y = y) :
    let q : ℂ → F := T ∘ periodicLoopCone p ha ∘ e.symm
    LipschitzWith (LT * (2 * La + Real.toNNReal ε) * B) q ∧
      MapsTo q (e '' closedBall (0 : ℂ) 1) K ∧ q (e 0) = p ∧
      (∀ t, q (e (circleMap 0 1 (2 * Real.pi * t - Real.pi))) = a t) ∧
      (∫ z in e '' closedBall (0 : ℂ) 1,
        (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤
        2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (LT : ℝ) ^ 2 *
          ((Real.pi / 2) * (∫ t in Icc (0 : ℝ) 1, ‖a t - p‖ ^ 2) +
            (1 / (8 * Real.pi)) * (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2)) := by
  have hε : 0 ≤ ε := (norm_nonneg (a 0 - p)).trans (haε 0)
  have hcircle (z : Circle) : ‖periodicCircleMap ha z - p‖ ≤ ε := by
    let ξ : loopCircle := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z +
      ((1 / 2 : ℝ) : loopCircle)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ξ
    change ‖ha.lift ξ - p‖ ≤ ε
    rw [← ht, Function.Periodic.lift_coe]
    exact haε t
  have hcone : LipschitzWith (2 * La + Real.toNNReal ε) (periodicLoopCone p ha) :=
    radialCone_lipschitz (periodicCircleMap_lipschitz ha hLip)
      (fun z => (hcircle z).trans (Real.le_coe_toNNReal ε))
  have hconeU : MapsTo (periodicLoopCone p ha) (closedBall (0 : ℂ) 1) U := by
    intro z hz
    apply hεU
    rw [mem_closedBall, dist_eq_norm]
    change ‖(p + ‖z‖ • (periodicCircleMap ha (radialDirection z) - p)) - p‖ ≤ ε
    rw [add_sub_cancel_left, norm_smul, norm_norm]
    have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    exact (mul_le_mul_of_nonneg_left (hcircle _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz1 hε)
  have hTLip : LipschitzWith LT T := lipschitzWith_of_nnnorm_fderiv_le hT hLT
  let q : ℂ → F := T ∘ periodicLoopCone p ha ∘ e.symm
  refine ⟨(hTLip.comp hcone).comp hei, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    exact hmap (by simpa only [Function.comp_apply, e.symm_apply_apply] using hconeU hy)
  · change T (periodicLoopCone p ha (e.symm (e 0))) = p
    rw [e.symm_apply_apply]
    exact (congrArg T (radialCone_zero p (periodicCircleMap ha))).trans (hfix p hp)
  · intro t
    change T (periodicLoopCone p ha (e.symm (e _))) = a t
    rw [e.symm_apply_apply, periodicLoopCone_boundary]
    exact hfix _ (haK t)
  · have hpre : e.symm ⁻¹' closedBall (0 : ℂ) 1 = e '' closedBall (0 : ℂ) 1 := by
      ext z
      constructor
      · intro hz
        exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [mem_preimage, e.symm_apply_apply] using hx
    have htrans := e.symm.integral_plane_dirichlet_energy_comp_le hei he (hTLip.comp hcone)
      measurableSet_closedBall (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    rw [hpre] at htrans
    have hpost := hT.integral_plane_dirichlet_energy_comp_le hLT hcone
      (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    have hbase := integral_energy_periodicLoopCone_le p ha hLip
    have h := htrans.trans (mul_le_mul_of_nonneg_left
      (hpost.trans (mul_le_mul_of_nonneg_left hbase (sq_nonneg (LT : ℝ)))) (by positivity))
    change (∫ z in e '' closedBall (0 : ℂ) 1,
      (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤ _
    simpa only [q, Function.comp_assoc, mul_assoc, mul_left_comm, mul_comm] using h

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem retracted_joinedLoop_affine_arc_homeomorph_filling
    (e : ℂ ≃ₜ ℂ) {A B : ℝ≥0} (he : LipschitzWith A e) (hei : LipschitzWith B e.symm)
    {K U : Set F} (a Γ : ℝ → F) {Ka KΓ J : ℝ≥0}
    (ha : LipschitzWith Ka a) (hΓ : LipschitzWith KΓ Γ) (hperiod : Function.Periodic Γ 1)
    (hInv : AntilipschitzWith J (hperiod.lift : loopCircle → F))
    {p₀ p₁ : ℝ} (hp : p₀ ≤ p₁) (hshort : p₁ - p₀ ≤ 2 / 3)
    (ha₀ : a 0 = Γ p₁) (ha₁ : a 1 = Γ p₀)
    (haK : MapsTo a (Icc (0 : ℝ) 1) K) (hΓK : range Γ ⊆ K)
    {η : ℝ} (hηU : closedBall (a 0) η ⊆ U)
    (hsmall : (1 + 2 * (KΓ : ℝ) * (J : ℝ)) *
      Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2) ≤ η)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U K)
    (hfix : ∀ y ∈ K, T y = y) :
    let b : ℝ → F := fun t => Γ ((1 - t) * p₀ + t * p₁)
    let q : ℂ → F := T ∘ periodicLoopCone (a 0) (joinedLoop_periodic a b) ∘ e.symm
    LipschitzWith
      (LT * (2 * max (2 * Ka) (2 * (KΓ * Real.nnabs (p₁ - p₀))) + Real.toNNReal η) * B) q ∧
      MapsTo q (e '' closedBall (0 : ℂ) 1) K ∧ q (e 0) = a 0 ∧
      (∀ t, q (e (circleMap 0 1 (2 * Real.pi * t - Real.pi))) = joinedLoop a b t) ∧
      (∫ z in e '' closedBall (0 : ℂ) 1,
        (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤
        2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (LT : ℝ) ^ 2 *
          ((Real.pi / 2) * (1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 +
            (2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi)) *
          (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2) := by
  let b : ℝ → F := fun t => Γ ((1 - t) * p₀ + t * p₁)
  let Ea : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2
  obtain ⟨hb₀, hb₁, hb, _, _, hder, hnorm, hgap⟩ :=
    joinedLoop_affine_arc_energy_and_norm_bound a Γ ha hΓ hperiod hInv hp hshort ha₀ ha₁
  have hjlip : LipschitzWith (max (2 * Ka) (2 * (KΓ * Real.nnabs (p₁ - p₀))))
      (joinedLoop a b) := joinedLoop_lipschitz ha hb hb₀.symm hb₁
  have hjK : ∀ t, joinedLoop a b t ∈ K :=
    fun t => mapsTo_joinedLoop_affine_arc haK hΓK (mem_univ t)
  have hjη : ∀ t, ‖joinedLoop a b t - a 0‖ ≤ η :=
    fun t => (hnorm t).trans hsmall
  obtain ⟨hLipq, hKq, hcenter, hboundary, henergy⟩ :=
    retracted_periodicLoopCone_homeomorph_filling e he hei (a 0) (haK (by norm_num)) hηU
      (joinedLoop_periodic a b) hjlip hjK hjη T hT hLT hmap hfix
  refine ⟨hLipq, hKq, hcenter, hboundary, ?_⟩
  have hbracket :
      (Real.pi / 2) * (∫ t in Icc (0 : ℝ) 1, ‖joinedLoop a b t - a 0‖ ^ 2) +
        (1 / (8 * Real.pi)) * (∫ t in Icc (0 : ℝ) 1, ‖deriv (joinedLoop a b) t‖ ^ 2) ≤
      ((Real.pi / 2) * (1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 +
        (2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi)) * Ea := by
    have h1 := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ Real.pi / 2)
    have h2 := mul_le_mul_of_nonneg_left hder (by positivity : 0 ≤ 1 / (8 * Real.pi))
    calc
      _ ≤ (Real.pi / 2) * ((1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 * Ea) +
          (1 / (8 * Real.pi)) * ((2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) * Ea) :=
        add_le_add h1 h2
      _ = _ := by ring
  exact henergy.trans ((mul_le_mul_of_nonneg_left hbracket (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryLensEnergy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryCap.lean ======
section


noncomputable section

open Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

private theorem circleMap_eq_of_coe_eq {s t : ℝ} (h : (s : loopCircle) = (t : loopCircle)) :
    circleMap 0 1 (2 * Real.pi * s) = circleMap 0 1 (2 * Real.pi * t) := by
  have hh := congrArg (fun x : loopCircle => (AddCircle.toCircle x : ℂ)) h
  simpa only [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, circleMap,
    Complex.ofReal_one, one_mul, zero_add] using hh

private theorem periodic_comp_lift {F : Type*} {Γ : ℝ → F} (hΓ : Function.Periodic Γ 1)
    (ψ : CircleDeg1Lift) : Function.Periodic (fun t => Γ (ψ t)) 1 := by
  intro t
  change Γ (ψ (t + 1)) = Γ (ψ t)
  rw [ψ.map_add_one, hΓ]

private theorem periodic_eq_of_coe_eq {F : Type*} {a : ℝ → F} (ha : Function.Periodic a 1)
    {s t : ℝ} (h : (s : loopCircle) = (t : loopCircle)) : a s = a t := by
  simpa only [Function.Periodic.lift_coe] using congrArg ha.lift h

private theorem lens_arc_endpoints {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    let α := Real.arccos (ρ / 2)
    let inner : ℝ → ℂ := fun s => circleMap (-1) ρ (-α + 2 * α * s)
    let outer : ℝ → ℂ := fun s => circleMap 0 1 (2 * α + (2 * Real.pi - 4 * α) * s)
    inner 1 = outer 0 ∧ outer 1 = inner 0 := by
  dsimp only
  constructor
  · convert circleMap_neg_one_arccos (by linarith : -2 ≤ ρ) (by linarith : ρ ≤ 2) using 1 <;>
      congr 1 <;> ring
  · symm
    convert circleMap_neg_one_neg_arccos (by linarith : -2 ≤ ρ) (by linarith : ρ ≤ 2) using 1 <;>
      congr 1 <;> ring

private theorem cap_boundary_profile_inner_outer
    {F : Type*} {q : ℂ → F} {a b : ℝ → F} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hab : a 1 = b 0) (hba : b 1 = a 0)
    (htrace : ∀ t : ℝ, q (lensBoundaryLoop ρ t) = joinedLoop a b t) :
    (∀ s ∈ Icc (0 : ℝ) 1,
      q (circleMap (-1) ρ (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s)) = a s) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      q (circleMap 0 1 (2 * Real.arccos (ρ / 2) +
        (2 * Real.pi - 4 * Real.arccos (ρ / 2)) * s)) = b s) := by
  have hend := lens_arc_endpoints hρ hρ1
  constructor
  · intro s hs
    have h := htrace (s / 2)
    rw [lensBoundaryLoop, joinedLoop_first hend.2 (by constructor <;> linarith [hs.1, hs.2]),
      joinedLoop_first hba (by constructor <;> linarith [hs.1, hs.2])] at h
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  · intro s hs
    have h := htrace ((s + 1) / 2)
    rw [lensBoundaryLoop, joinedLoop_second hend.1 hend.2
      (by constructor <;> linarith [hs.1, hs.2]),
      joinedLoop_second hab hba (by constructor <;> linarith [hs.1, hs.2])] at h
    have he : 2 * ((s + 1) / 2) - 1 = s := by ring
    simpa only [he] using h

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_boundary_cap_of_short_lift_increment
    {K U : Set F} (Γ : ℝ → F) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ Γ) (hperiod : Function.Periodic Γ 1)
    (hInv : AntilipschitzWith J (hperiod.lift : loopCircle → F)) (hΓK : range Γ ⊆ K)
    (f : ℂ → F) {Kf : ℝ≥0} (hf : LipschitzWith Kf f)
    (hfK : MapsTo f (closedBall (0 : ℂ) 1) K)
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ)
    (htrace : ∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψ t))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hshort : ψ (1 - Real.arccos (ρ / 2) / Real.pi) -
      ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3)
    {η : ℝ}
    (hηU : closedBall (f (circleMap (-1) ρ (-Real.arccos (ρ / 2)))) η ⊆ U)
    (hsmall : (1 + 2 * (KΓ : ℝ) * (J : ℝ)) * Real.sqrt
      (∫ s in Icc (0 : ℝ) 1, ‖deriv (fun s => f (circleMap (-1) ρ
        (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s))) s‖ ^ 2) ≤ η)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U K)
    (hfix : ∀ y ∈ K, T y = y) :
    let a₀ := Real.arccos (ρ / 2) / Real.pi
    let b₀ := 1 - a₀
    let a : ℝ → F := fun s => f (circleMap (-1) ρ
      (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s))
    let b : ℝ → F := fun s => Γ ((1 - s) * ψ a₀ + s * ψ b₀)
    ∃ (ψbar : CircleDeg1Lift) (h : ℂ ≃ₜ ℂ) (q : ℂ → F),
      Continuous ψbar ∧
      EqOn ψbar ψ (⋃ k : ℤ, Ioo (a₀ + k) (b₀ + k))ᶜ ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        ψbar (a₀ + s * (b₀ - a₀)) = (1 - s) * ψ a₀ + s * ψ b₀) ∧
      h '' closedBall (0 : ℂ) 1 = boundaryLens ρ ∧
      (∀ t : ℝ, h (circleMap 0 1 (2 * Real.pi * t - Real.pi)) = lensBoundaryLoop ρ t) ∧
      q = T ∘ periodicLoopCone (a 0) (joinedLoop_periodic a b) ∘ h.symm ∧
      (∃ Cq : ℝ≥0, LipschitzWith Cq q) ∧
      MapsTo q (boundaryLens ρ) K ∧
      EqOn q f (closedBall (0 : ℂ) 1 ∩ sphere (-1) ρ) ∧
      (∀ t : ℝ, attachBoundaryCap f q ρ (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψbar t)) ∧
      (∫ z in boundaryLens ρ,
        (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤
        2 * (144 * (16 * Real.pi + 1) * (18 * Real.pi ^ 2 + 1)) ^ 2 * (LT : ℝ) ^ 2 *
          ((Real.pi / 2) * (1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 +
            (2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi)) *
          (∫ s in Icc (0 : ℝ) 1, ‖deriv a s‖ ^ 2) := by
  let α := Real.arccos (ρ / 2)
  let a₀ := α / Real.pi
  let b₀ := 1 - a₀
  let inner : ℝ → ℂ := fun s => circleMap (-1) ρ (-α + 2 * α * s)
  let outer : ℝ → ℂ := fun s => circleMap 0 1 (2 * α + (2 * Real.pi - 4 * α) * s)
  let a : ℝ → F := f ∘ inner
  let b : ℝ → F := fun s => Γ ((1 - s) * ψ a₀ + s * ψ b₀)
  have hα : 0 < α := Real.arccos_pos.mpr (by linarith)
  have hαhalf : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
  have ha₀ : 0 < a₀ := div_pos hα Real.pi_pos
  have ha₀b₀ : a₀ < b₀ := by
    have h : α / Real.pi < 1 / 2 :=
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
    dsimp only [a₀, b₀]
    nlinarith
  have hb₀a₀ : b₀ < a₀ + 1 := by dsimp only [b₀]; linarith
  have houter (s : ℝ) : outer s = circleMap 0 1 (2 * Real.pi * (a₀ + s * (b₀ - a₀))) := by
    dsimp only [outer]
    congr 1
    dsimp only [a₀, b₀]
    field_simp
    ring
  have hend := lens_arc_endpoints hρ hρ1
  change inner 1 = outer 0 ∧ outer 1 = inner 0 at hend
  have ha₀eq : a 0 = Γ (ψ b₀) := by
    change f (inner 0) = _
    rw [← hend.2, houter]
    simpa only [mul_zero, zero_add, one_mul, add_sub_cancel] using htrace b₀
  have ha₁eq : a 1 = Γ (ψ a₀) := by
    change f (inner 1) = _
    rw [hend.1, houter]
    simpa only [mul_zero, zero_mul, add_zero] using htrace a₀
  have haLip : LipschitzWith (Kf * (Real.nnabs ρ * Real.nnabs (2 * α))) a := by
    have hparam : LipschitzWith (Real.nnabs (2 * α)) (fun s : ℝ => -α + 2 * α * s) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, Real.coe_nnabs]
      exact le_rfl
    exact hf.comp ((lipschitzWith_circleMap (-1) ρ).comp hparam)
  have haK : MapsTo a (Icc (0 : ℝ) 1) K := by
    intro s hs
    apply hfK
    apply Complex.circleMap_neg_one_mem_closedBall ρ hρ.le (hρ1.le.trans (by norm_num))
    change -α ≤ -α + 2 * α * s ∧ -α + 2 * α * s ≤ α
    constructor <;> nlinarith [hs.1, hs.2]
  obtain ⟨ψbar, hψbar, hsame, hline, _, _⟩ :=
    ψ.exists_continuous_affine_interpolation hψ ha₀b₀ hb₀a₀
  obtain ⟨h, hLip, hInvLip, himage, _, hboundary⟩ :=
    exists_natural_boundaryLens_bilipschitz_homeomorph hρ hρ1.le
  let q : ℂ → F := T ∘ periodicLoopCone (a 0) (joinedLoop_periodic a b) ∘ h.symm
  obtain ⟨hqLip, hqK, _, hqBoundary, hqEnergy⟩ :=
    retracted_joinedLoop_affine_arc_homeomorph_filling h hLip hInvLip a Γ haLip hΓ hperiod hInv
      (ψ.monotone ha₀b₀.le) hshort ha₀eq ha₁eq haK hΓK
      (by simpa only [a, inner, Function.comp_apply, mul_zero, add_zero, α] using hηU)
      hsmall T hT hLT hmap hfix
  have hqTrace (t : ℝ) : q (lensBoundaryLoop ρ t) = joinedLoop a b t := by
    rw [← hboundary t]
    exact hqBoundary t
  have hab : a 1 = b 0 := by simpa only [b, sub_zero, one_mul, zero_mul, add_zero] using ha₁eq
  have hba : b 1 = a 0 := by simpa only [b, sub_self, zero_mul, one_mul, zero_add] using ha₀eq.symm
  obtain ⟨hqi, hqo⟩ := cap_boundary_profile_inner_outer hρ hρ1 hab hba hqTrace
  have hseam : EqOn q f (closedBall (0 : ℂ) 1 ∩ sphere (-1) ρ) := by
    intro z hz
    have hz' : z ∈ circleMap (-1) ρ '' Icc (-α) α := by
      rw [← sphere_inter_closedDisk_eq_inner_arc_image hρ (hρ1.le.trans (by norm_num))]
      exact ⟨hz.2, hz.1⟩
    obtain ⟨θ, hθ, rfl⟩ := hz'
    let s := (θ + α) / (2 * α)
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      constructor
      · apply div_nonneg <;> linarith [hθ.1]
      · apply (div_le_one (by positivity : 0 < 2 * α)).mpr
        linarith [hθ.2]
    have he : -α + 2 * α * s = θ := by dsimp only [s]; field_simp; ring
    have hx := hqi s hs
    change q (circleMap (-1) ρ (-α + 2 * α * s)) = f (circleMap (-1) ρ (-α + 2 * α * s)) at hx
    simpa only [he] using hx
  have hqOuter (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      q (circleMap 0 1 (2 * Real.pi * (a₀ + s * (b₀ - a₀)))) =
        Γ (ψbar (a₀ + s * (b₀ - a₀))) := by
    rw [hline s hs]
    change q _ = b s
    rw [← houter]
    exact hqo s hs
  have hcapTrace (t : ℝ) : attachBoundaryCap f q ρ (circleMap 0 1 (2 * Real.pi * t)) =
      Γ (ψbar t) := by
    let x : ℂ := circleMap 0 1 (2 * Real.pi * t)
    have hxd : x = (diskBoundary (t : loopCircle) : ℂ) := by
      simp only [x, diskBoundary_coe, circleMap, Complex.ofReal_one, one_mul, zero_add]
    have hxD : x ∈ closedBall (0 : ℂ) 1 := circleMap_mem_closedBall _ (by norm_num) _
    by_cases hxin : x ∈ ball (-1 : ℂ) ρ
    · have htmem : (t : loopCircle) ∈ (fun s : ℝ => (s : loopCircle)) '' Ioo a₀ b₀ := by
        apply (diskBoundary_mem_ball_iff_mem_outer_arc hρ (hρ1.trans (by norm_num)) _).mp
        rwa [← hxd]
      obtain ⟨t₀, ht₀, hcoe⟩ := htmem
      let s := (t₀ - a₀) / (b₀ - a₀)
      have hs : s ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (sub_nonneg.mpr ht₀.1.le) (sub_pos.mpr ha₀b₀).le
        · exact (div_le_one (sub_pos.mpr ha₀b₀)).mpr (by linarith [ht₀.2])
      have he : a₀ + s * (b₀ - a₀) = t₀ := by
        dsimp only [s]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha₀b₀.ne')]
        ring
      have hqt := hqOuter s hs
      rw [he] at hqt
      rw [show attachBoundaryCap f q ρ x = q x from attachBoundaryCap_inner f q ρ
        (by simpa only [mem_closedBall, dist_eq_norm, sub_neg_eq_add] using
          (ball_subset_closedBall hxin))]
      change q (circleMap 0 1 (2 * Real.pi * t)) = _
      rw [← circleMap_eq_of_coe_eq hcoe, hqt]
      exact periodic_eq_of_coe_eq (periodic_comp_lift hperiod ψbar) hcoe
    · have htout : t ∉ ⋃ k : ℤ, Ioo (a₀ + k) (b₀ + k) := by
        intro htmem
        obtain ⟨k, hk⟩ := mem_iUnion.mp htmem
        apply hxin
        rw [hxd]
        apply (diskBoundary_mem_ball_iff_mem_outer_arc hρ (hρ1.trans (by norm_num)) _).mpr
        refine ⟨t - (k : ℝ), ⟨by linarith [hk.1], by linarith [hk.2]⟩, ?_⟩
        have hk0 : ((k : ℝ) : loopCircle) = 0 :=
          (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
        change ((t - (k : ℝ) : ℝ) : loopCircle) = (t : loopCircle)
        rw [AddCircle.coe_sub, hk0, sub_zero]
      have hout := attachBoundaryCap_outer f q ρ hseam hxD
        (by simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, not_lt] using hxin)
      rw [hsame htout]
      exact hout.trans (htrace t)
  refine ⟨ψbar, h, q, hψbar, hsame, hline, himage, hboundary, rfl, ⟨_, hqLip⟩,
    by simpa only [himage] using hqK, hseam, hcapTrace, ?_⟩
  have hcoef :
      2 * (Real.toNNReal (12 * ρ * (16 * Real.pi + 1)) : ℝ) ^ 2 *
        (Real.toNNReal ((12 / ρ) * (18 * Real.pi ^ 2 + 1)) : ℝ) ^ 2 * (LT : ℝ) ^ 2 =
        2 * (144 * (16 * Real.pi + 1) * (18 * Real.pi ^ 2 + 1)) ^ 2 * (LT : ℝ) ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    field_simp
    ring
  simpa only [himage, hcoef, q, a, b, inner, α, a₀, b₀, Function.comp_def] using hqEnergy

end DifferentialGeometry.Analysis

namespace CircleDeg1Lift

theorem sub_shifted_arccos_endpoints_le_two_thirds
    (ψ : CircleDeg1Lift)
    (h₁ : ψ (1 / 3 : ℝ) = ψ 0 + 1 / 3)
    (h₂ : ψ (2 / 3 : ℝ) = ψ 0 + 2 / 3)
    (d : ℝ) {ρ : ℝ} (hρ1 : ρ < 1) :
    ψ (d + (1 - Real.arccos (ρ / 2) / Real.pi)) -
      ψ (d + Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3 := by
  apply ψ.sub_le_two_thirds_of_map_thirds h₁ h₂
  have h := Real.one_sub_two_mul_arccos_div_pi_lt_one_third hρ1
  calc
    _ = 1 - 2 * Real.arccos (ρ / 2) / Real.pi := by ring
    _ ≤ 1 / 3 := h.le

end CircleDeg1Lift

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryCap.lean ======
