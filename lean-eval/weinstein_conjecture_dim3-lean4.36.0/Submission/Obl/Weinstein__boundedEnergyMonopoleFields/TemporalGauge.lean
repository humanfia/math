import Submission.Lib.MonopoleVortices

/-! # Temporal gauge for a scalar connection on a Reeb flow box -/

noncomputable section

namespace Submission.Obl.Weinstein__boundedEnergyMonopoleFields

open Submission.Lib.MonopoleVortices
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval

private theorem box_open : IsOpen box := isOpen_Ioo.prod Metric.isOpen_ball

private def temporalPrimitive (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (p : BoxSpace) : ℝ :=
  ∫ s in 0..p.1, A (s, p.2) (1, 0)

private theorem temporalPrimitive_smooth {A : BoxSpace → BoxSpace →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A box) : ContDiffOn ℝ ∞ (temporalPrimitive A) box := by
  let j (q : BoxSpace × ℝ) : BoxSpace := (q.1.1 * q.2, q.1.2)
  have hj : ContDiff ℝ ∞ j :=
    ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)
  have hmap : MapsTo j (box ×ˢ [[(0 : ℝ), 1]]) box := by
    rintro ⟨⟨s, z⟩, u⟩ ⟨⟨hs, hz⟩, hu⟩
    rw [uIcc_of_le zero_le_one] at hu
    refine ⟨abs_lt.mp ?_, hz⟩
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (abs_nonneg s) hu.2).trans_lt (abs_lt.mpr hs)
  let f (p : BoxSpace) (t : ℝ) := A (j (p, t)) (1, 0)
  have hsm : ContDiffOn ℝ ∞ f.uncurry (box ×ˢ [[(0 : ℝ), 1]]) :=
    (hA.comp hj.contDiffOn hmap).clm_apply contDiffOn_const
  have hI := hsm.parametric_intervalIntegral (μ := volume) box_open
  apply (contDiff_fst.contDiffOn.mul hI).congr
  intro p _
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t ↦ A (t, p.2) (1, 0)) p.1
  simpa only [mul_zero, mul_one, smul_eq_mul, temporalPrimitive, Pi.mul_apply, j, f] using h.symm

private theorem temporalPrimitive_time {A : BoxSpace → BoxSpace →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A box) {p : BoxSpace} (hp : p ∈ box) :
    (fderiv ℝ (temporalPrimitive A) p) (1, 0) = A p (1, 0) := by
  let u (t : ℝ) := A (t, p.2) (1, 0)
  have hu : ContinuousOn u (Ioo (-1 : ℝ) 1) :=
    (hA.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht ↦ ⟨ht, hp.2⟩)).clm_apply continuousOn_const
  have h₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hseg : [[0, p.1]] ⊆ Ioo (-1 : ℝ) 1 := (ordConnected_Ioo).uIcc_subset h₀ hp.1
  have htp : HasDerivAt (fun t ↦ temporalPrimitive A (t, p.2)) (u p.1) p.1 :=
    intervalIntegral.integral_hasDerivAt_right ((hu.mono hseg).intervalIntegrable)
      (hu.stronglyMeasurableAtFilter isOpen_Ioo p.1 hp.1)
      (hu.continuousAt (isOpen_Ioo.mem_nhds hp.1))
  have hdiff := ((temporalPrimitive_smooth hA _ hp).contDiffAt
    (box_open.mem_nhds hp)).differentiableAt (by simp)
  have htime := hdiff.hasFDerivAt.comp (f := fun t : ℝ ↦ (t, p.2)) p.1
    (hasFDerivAt_prodMk_left p.1 p.2)
  exact DFunLike.congr_fun (htime.unique htp.hasFDerivAt) 1 |>.trans (one_smul ℝ _)

private def unitPhase (χ : BoxSpace → ℝ) (p : BoxSpace) : ℂ := Complex.exp (χ p * Complex.I)

/-- Subtract the exact form determined by the time component of a real connection.
The accompanying unit phase preserves the curvature and intertwines all scalar
covariant derivatives, including those of both spinor components. -/
theorem exists_temporalGauge (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (hA : ContDiffOn ℝ ∞ A box) :
    ∃ (B : BoxSpace → BoxSpace →L[ℝ] ℝ) (g : BoxSpace → ℂ),
      ContDiffOn ℝ ∞ B box ∧ ContDiffOn ℝ ∞ g box ∧
      ∀ p ∈ box, ‖g p‖ = 1 ∧ (∀ s : ℝ, B p (s, 0) = 0) ∧
        (∀ v w, curv B p v w = curv A p v w) ∧
        ∀ u : BoxSpace → ℂ, DifferentiableAt ℝ u p → ∀ v,
          cov B (g * u) p v = g p * cov A u p v := by
  let χ := temporalPrimitive A
  let B := A - fderiv ℝ χ
  have hχ := temporalPrimitive_smooth hA
  have hdχ : ContDiffOn ℝ ∞ (fderiv ℝ χ) box := hχ.fderiv_of_isOpen box_open (by simp)
  refine ⟨B, unitPhase χ, hA.sub hdχ, ?_, ?_⟩
  · exact ((Complex.ofRealCLM.contDiff.contDiffOn.comp hχ (mapsTo_univ _ _)).mul
      (contDiffOn_const (c := Complex.I))).cexp
  intro p hp
  have hnh := box_open.mem_nhds hp
  have hch := (hχ p hp).contDiffAt hnh
  have hdif := hch.differentiableAt (by simp)
  refine ⟨Complex.norm_exp_ofReal_mul_I _, ?_, ?_, ?_⟩
  · intro s
    have he : B p (1, 0) = 0 := sub_eq_zero.mpr (temporalPrimitive_time hA hp).symm
    rw [show ((s, 0) : BoxSpace) = s • (1, 0) by simp, map_smul, he, smul_zero]
  · intro v w
    have hdA := ((hA p hp).contDiffAt hnh).differentiableAt (by simp)
    have hdd := ((hdχ p hp).contDiffAt hnh).differentiableAt (by simp)
    simp only [curv, B, fderiv_sub hdA hdd, sub_apply]
    rw [hch.isSymmSndFDerivAt (by simp) v w]
    ring
  · intro u hu v
    have hφ := (Complex.ofRealCLM.hasFDerivAt.comp p hdif.hasFDerivAt).mul_const Complex.I
    have hg := hφ.cexp
    have hprod := (hg.mul hu.hasFDerivAt).fderiv
    change fderiv ℝ (unitPhase χ * u) p v + _ = _
    rw [show fderiv ℝ (unitPhase χ * u) p = _ from hprod]
    simp only [cov, B, Pi.sub_apply, sub_apply, Complex.ofReal_sub,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, unitPhase, smul_eq_mul, Pi.mul_apply, Function.comp_apply, χ]
    ring

end Submission.Obl.Weinstein__boundedEnergyMonopoleFields
