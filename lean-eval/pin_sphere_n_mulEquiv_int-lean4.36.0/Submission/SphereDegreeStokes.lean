import Submission.SphereDegreeIntegral

open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Submission.SphereDegreeStokes

open Filter MeasureTheory Set
open Submission.SphereRegularApprox
open Submission.SphereDegreeIntegral

variable {m : ℕ}

/-- Ambient coordinates for a homotopy: coordinate zero is time and the
remaining coordinates are the cubical variables. -/
abbrev HomotopyAmbient (m : ℕ) :=
  Fin (m + 2) → ℝ

/-- The standard coordinate vectors. -/
def coordinateBasis (m : ℕ) :
    Fin (m + 2) → HomotopyAmbient m :=
  fun i => Pi.single i 1

/-- The pulled-back sphere volume form for a homotopy. -/
def pulledVolume
    (U : HomotopyAmbient m → Target m)
    (z : HomotopyAmbient m) :
    HomotopyAmbient m [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  (SphereDegreeForm.volumeForm m (U z)).compContinuousLinearMap
    (fderiv ℝ U z)

/-- The flux vector associated to the pulled-back volume form.  Its
divergence is the exterior derivative of that form. -/
def flux
    (U : HomotopyAmbient m → Target m)
    (z : HomotopyAmbient m) :
    HomotopyAmbient m :=
  fun i =>
    (-1 : ℝ) ^ i.val *
      pulledVolume U z (i.removeNth (coordinateBasis m))

theorem fderiv_not_surjective_of_eventually_norm_eq_one
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : E → F} {z : E}
    (hU : DifferentiableAt ℝ U z)
    (hnorm : (fun y => ‖U y‖) =ᶠ[𝓝 z] fun _ => 1) :
    ¬Function.Surjective (fderiv ℝ U z) := by
  let L := fderiv ℝ U z
  have hnormSq :
      (fun y => ‖U y‖ ^ 2) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [hnorm] with y hy
    rw [hy]
    norm_num
  have hzero :
      2 • (innerSL ℝ (U z)).comp L = 0 := by
    exact
      hU.hasFDerivAt.norm_sq.unique <|
        (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq hnormSq
  intro hsurj
  obtain ⟨w, hw⟩ := hsurj (U z)
  have horth :
      (2 : ℝ) * inner ℝ (U z) (L w) = 0 := by
    have h := congrArg (fun A : E →L[ℝ] ℝ => A w) hzero
    simpa [L, innerSL_apply_apply ℝ] using h
  have hnormAt : ‖U z‖ = 1 :=
    hnorm.self_of_nhds
  rw [hw, real_inner_self_eq_norm_sq, hnormAt] at horth
  norm_num at horth

theorem image_family_linearDependent
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Target m)
    (hL : ¬Function.Surjective L)
    (v : Fin (m + 2) → E) :
    ¬LinearIndependent ℝ (fun i => L (v i)) := by
  intro hIndependent
  have hspan :
      Submodule.span ℝ (Set.range fun i => L (v i)) = ⊤ :=
    hIndependent.span_eq_top_of_card_eq_finrank (by simp [Target])
  have hrange :
      Submodule.span ℝ (Set.range fun i => L (v i)) ≤
        LinearMap.range L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  apply hL
  exact LinearMap.range_eq_top.mp (top_unique (hspan ▸ hrange))

/-- A sphere-valued map has closed pulled-back top-degree volume form.  The
key point is that its derivative cannot be onto: every derivative vector is
tangent to the unit sphere. -/
theorem extDeriv_pulledVolume_eq_zero
    {U : HomotopyAmbient m → Target m}
    {z : HomotopyAmbient m}
    (hU : ContDiffAt ℝ 2 U z)
    (hnorm : (fun y => ‖U y‖) =ᶠ[𝓝 z] fun _ => 1) :
    extDeriv (pulledVolume U) z = 0 := by
  rw [show pulledVolume U =
      fun z =>
        (SphereDegreeForm.volumeForm m (U z)).compContinuousLinearMap
          (fderiv ℝ U z) by rfl]
  rw [extDeriv_pullback
    ((SphereDegreeForm.contDiff_volumeForm m).differentiable
      (by simp)).differentiableAt
    hU (by norm_num)]
  apply ContinuousAlternatingMap.ext
  intro v
  change
    extDeriv (SphereDegreeForm.volumeForm m) (U z)
        (fun i => fderiv ℝ U z (v i)) = 0
  exact
    AlternatingMap.map_linearDependent
      (extDeriv (SphereDegreeForm.volumeForm m) (U z)).toAlternatingMap
      (fun i => fderiv ℝ U z (v i))
        (image_family_linearDependent (fderiv ℝ U z)
        (fderiv_not_surjective_of_eventually_norm_eq_one
          (hU.differentiableAt (by norm_num)) hnorm) v)

theorem differentiableAt_pulledVolume
    {U : HomotopyAmbient m → Target m}
    {z : HomotopyAmbient m}
    (hU : ContDiffAt ℝ 2 U z) :
    DifferentiableAt ℝ (pulledVolume U) z := by
  unfold pulledVolume
  have hform :
      DifferentiableAt ℝ
        (fun z => SphereDegreeForm.volumeForm m (U z)) z :=
    (contDiffAt_const.clm_apply hU).differentiableAt (by norm_num)
  have hderiv :
      DifferentiableAt ℝ (fderiv ℝ U) z :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  exact
    hform.continuousAlternatingMapCompContinuousLinearMap hderiv

theorem differentiableAt_flux
    {U : HomotopyAmbient m → Target m}
    {z : HomotopyAmbient m}
    (hU : ContDiffAt ℝ 2 U z) :
    DifferentiableAt ℝ (flux U) z := by
  unfold flux
  apply differentiableAt_pi.mpr
  intro i
  exact (differentiableAt_const (c := (-1 : ℝ) ^ i.val)).mul
    ((differentiableAt_pulledVolume hU)
      |>.continuousAlternatingMap_apply_const
        (i.removeNth (coordinateBasis m)))

/-- Coordinate divergence of `flux` is the exterior derivative of the
pulled-back form. -/
theorem divergence_flux_eq_extDeriv
    {U : HomotopyAmbient m → Target m}
    {z : HomotopyAmbient m}
    (hU : ContDiffAt ℝ 2 U z) :
    (∑ i, fderiv ℝ (flux U) z (coordinateBasis m i) i) =
      extDeriv (pulledVolume U) z
        (coordinateBasis m) := by
  rw [extDeriv_apply
    (differentiableAt_pulledVolume hU)
    (coordinateBasis m)]
  apply Finset.sum_congr rfl
  intro i _
  have hcomponent := congrArg
    (fun L : HomotopyAmbient m →L[ℝ] ℝ =>
      L (coordinateBasis m i))
    (fderiv_apply (differentiableAt_flux hU) i)
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] at hcomponent
  rw [← hcomponent]
  change
    fderiv ℝ
        (fun z =>
          (-1 : ℝ) ^ i.val *
            pulledVolume U z
              (i.removeNth (coordinateBasis m))) z
        (coordinateBasis m i) =
      (-1 : ℤ) ^ i.val •
        fderiv ℝ
          (fun z =>
            pulledVolume U z
              (i.removeNth (coordinateBasis m))) z
          (coordinateBasis m i)
  rw [fderiv_const_mul]
  · simp only [smul_apply, smul_eq_mul, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  · exact
      (differentiableAt_pulledVolume hU)
        |>.continuousAlternatingMap_apply_const
          (i.removeNth (coordinateBasis m))

end Submission.SphereDegreeStokes
