import Mathlib
import Submission.Vendor.LeanPool.NavierStokesAndEuler.NavierStokes.ParametricODE
import Submission.Vendor.LeanPool.NavierStokesAndEuler.NavierStokes.SmoothPathFamily
import Submission.Obl.constant_curvature_sphere.LinearFrobenius

open Set
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open NavierStokes.ParametricODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ}

/-- In finite dimension a prescribed operator derivative is determined by its evaluations. -/
theorem hasDerivWithinAt_clm_of_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] F} {f' : E →L[ℝ] F} {S : Set ℝ} {t : ℝ}
    (hf : ∀ v, HasDerivWithinAt (fun s => f s v) (f' v) S t) :
    HasDerivWithinAt f f' S t := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let c := (e.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin n))
  have hc : HasDerivWithinAt (fun s => c (f s)) (c f') S t :=
    hasDerivWithinAt_pi.mpr (fun i => hf _)
  have h := c.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hc
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

/-- The fundamental solution on a closed time interval, extended by endpoint values. -/
noncomputable def linearTransport (hab : a ≤ b) (A : Coefficient a b E) (t : ℝ) : E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ (projIcc a b hab t)).comp
    ((resolvent hab A).comp constantCurve)

theorem linearTransport_apply (hab : a ≤ b) (A : Coefficient a b E) (t : ℝ) (v : E) :
    linearTransport hab A t v = extend hab (solution hab A v 0) t := by
  simp [linearTransport, solution, source, extend]

theorem linearTransport_initial (hab : a ≤ b) (A : Coefficient a b E) :
    linearTransport hab A a = ContinuousLinearMap.id ℝ E := by
  ext v
  rw [linearTransport_apply]
  simpa [extend, projIcc_of_mem hab (show a ∈ Icc a b from ⟨le_rfl, hab⟩)] using
    solution_initial hab A v 0

theorem linearTransport_hasDerivWithinAt (hab : a ≤ b) (A : Coefficient a b E)
    (v : E) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => linearTransport hab A s v)
      (A ⟨t, ht⟩ (linearTransport hab A t v)) (Icc a b) t := by
  simp only [linearTransport_apply]
  have he : extend hab (solution hab A v 0) t = solution hab A v 0 ⟨t, ht⟩ :=
    extend_coe hab _ ⟨t, ht⟩
  simpa only [ContinuousMap.zero_apply, add_zero, he] using
    solution_hasDerivWithinAt hab A v 0 ⟨t, ht⟩

theorem continuous_linearTransport_apply (hab : a ≤ b) :
    Continuous (fun p : Coefficient a b E × ℝ × E => linearTransport hab p.1 p.2.1 p.2.2) := by
  simp only [linearTransport_apply, solution, source, map_zero, add_zero, extend]
  exact continuous_eval.comp
    ((((contDiff_resolvent hab).continuous.comp continuous_fst).clm_apply
      (constantCurve.continuous.comp continuous_snd.snd)).prodMk
        ((show Continuous (projIcc a b hab) from continuous_projIcc).comp continuous_snd.fst))

/-- Transport commutes with a fixed change of linear coordinates. -/
theorem linearTransport_conjugate (hab : a ≤ b) (A B : Coefficient a b E)
    (F : E →L[ℝ] E)
    (hAB : ∀ t : Icc a b, ∀ v, F (A t v) = B t (F v))
    {t : ℝ} (ht : t ∈ Icc a b) (v : E) :
    F (linearTransport hab A t v) = linearTransport hab B t (F v) := by
  have hcA : Continuous (fun s => linearTransport hab A s v) := by
    simpa only [linearTransport_apply] using continuous_extend hab (solution hab A v 0)
  have hu : Continuous (fun s => F (linearTransport hab A s v)) := F.continuous.comp hcA
  have hw : Continuous (fun s => linearTransport hab B s (F v)) := by
    simpa only [linearTransport_apply] using continuous_extend hab (solution hab B (F v) 0)
  apply Submission.Obl.constant_curvature_sphere.LinearFrobenius.linear_solution_unique_within
    hab (extend hab B) (fun _ => 0) (continuous_extend hab B).continuousOn
    hu.continuousOn hw.continuousOn _ _ _ ht
  · intro s hs
    have hd := F.hasFDerivAt.comp_hasDerivWithinAt s
      (linearTransport_hasDerivWithinAt hab A v hs)
    have he : extend hab B s = B ⟨s, hs⟩ := extend_coe hab B ⟨s, hs⟩
    simpa only [hAB, he, add_zero, Function.comp_def] using hd
  · intro s hs
    have he : extend hab B s = B ⟨s, hs⟩ := extend_coe hab B ⟨s, hs⟩
    simpa only [he, add_zero] using linearTransport_hasDerivWithinAt hab B (F v) hs
  · simp only [linearTransport_initial, ContinuousLinearMap.id_apply]

/-- Zero velocity on the closed interval implies equality also at its endpoints. -/
theorem eq_of_hasDerivWithinAt_zero {f : ℝ → E}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : f s = f t := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun _ _ => show ‖(0 : E)‖ ≤ (0 : ℝ) by simp) ht hs
  exact sub_eq_zero.mp (by simpa using h)

/-- Metric compatibility of the time connection makes its transport an isometry. -/
theorem linearTransport_preserves_metric (hab : a ≤ b) (A : Coefficient a b E)
    (G G' : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ t ∈ Icc a b, HasDerivWithinAt G (G' t) (Icc a b) t)
    (hcompat : ∀ t (ht : t ∈ Icc a b) v w,
      G' t v w + G t (A ⟨t, ht⟩ v) w + G t v (A ⟨t, ht⟩ w) = 0)
    {t : ℝ} (ht : t ∈ Icc a b) (v w : E) :
    G t (linearTransport hab A t v) (linearTransport hab A t w) = G a v w := by
  have hd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt
      (fun r => G r (linearTransport hab A r v) (linearTransport hab A r w)) 0 (Icc a b) s := by
    convert ((hG s hs).clm_apply (linearTransport_hasDerivWithinAt hab A v hs)).clm_apply
      (linearTransport_hasDerivWithinAt hab A w hs) using 1
    simpa only [add_apply] using (hcompat s hs
      (linearTransport hab A s v) (linearTransport hab A s w)).symm
  have he := eq_of_hasDerivWithinAt_zero hd ht (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
  simpa only [linearTransport_initial, ContinuousLinearMap.id_apply] using he

/-- In finite dimension an isometric fundamental solution covers every target frame. -/
theorem linearTransport_bijective [FiniteDimensional ℝ E]
    (hab : a ≤ b) (A : Coefficient a b E)
    (G G' : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ t ∈ Icc a b, HasDerivWithinAt G (G' t) (Icc a b) t)
    (hcompat : ∀ t (ht : t ∈ Icc a b) v w,
      G' t v w + G t (A ⟨t, ht⟩ v) w + G t v (A ⟨t, ht⟩ w) = 0)
    (hpos : ∀ v, G a v v = 0 → v = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    Function.Bijective (linearTransport hab A t) := by
  have hi : Function.Injective (linearTransport hab A t) := by
    intro v w hv
    apply sub_eq_zero.mp
    apply hpos
    rw [← linearTransport_preserves_metric hab A G G' hG hcompat ht (v - w) (v - w)]
    simp [map_sub, hv]
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (linearTransport hab A t).toLinearMap)).mp hi⟩

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
