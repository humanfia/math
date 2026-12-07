import Submission.Obl.Surgery__cutTorusClutchingPeriod.SpokeLoop
import Submission.Obl.Surgery__cutTorusClutchingPeriod.PolarCoordinates

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke

open Submission.Lib TetrahedronIntegral TetrahedronTorus DiskCoordinates PolarCoordinates
open Submission.Obl.Configuration__existsClutchingPropagator Set Filter NormedSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {T : CutTorus} (D : RadialCylinder T)

abbrev rebasedPairs (T : CutTorus) := pairMap id (fiberChange T)
abbrev rebasedPolar (T : CutTorus) := polarMap id (fiberChange T)

def basedForm := pull (rebasedPolar T) (gluedForm D)

theorem fiber_fixed (T : CutTorus) : ∃ r < (1:ℝ), FixedOutside (fiber T) r := by
  obtain ⟨r,hr,h⟩ := seam_fixed T
  exact ⟨r,hr,(h 0 (left_mem_Icc.mpr zero_le_one)).symm⟩

theorem smoothAt_rebasedPolar {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ (rebasedPolar T) z := by
  obtain ⟨r,hr,h⟩ := fiber_fixed T
  exact smoothAt_polarMap contDiff_id _ hr h hu

theorem based_smooth {z : PolarChart} (hr : 0 ≤ z.2.2.1) (hu : ‖z.2.2.2‖ = 1) :
    ContDiffAt ℝ ∞ (basedForm D) z := by
  have hn : z.2.2.2 ≠ 0 := by intro e; simp [e] at hu
  obtain ⟨a,ha,hf⟩ := fiber_fixed T
  exact smoothAt_pull (f := rebasedPolar T)
    (gluedForm_smooth D (z := rebasedPolar T z) (mul_nonneg hr (norm_nonneg _))
      (norm_normalize (chord_ne_zero (fiberChange T) ha hf hn))) (smoothAt_rebasedPolar hn)

theorem based_interior {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    interior (basedForm D) z = pull (rebasedPairs T) (interior (gluedForm D)) z := by
  obtain ⟨r,hr,hf⟩ := fiber_fixed T
  exact pull_commute _ (f := pairPolar) (B := rebasedPolar T) (A := rebasedPairs T) (g := pairPolar)
    (funext fun w ↦ polarMap_pair id _ w hr hf)
    ((smoothAt_pairPolar hd).differentiableAt (by simp))
    ((smoothAt_rebasedPolar (z := pairPolar z) ((normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm))).differentiableAt (by simp))
    ((smooth_pairMap contDiff_id _).differentiable (by simp) _)
    ((smoothAt_pairPolar (z := rebasedPairs T z) ((fiber T).injective.ne hd)).differentiableAt (by simp))

theorem based_closed {z : PairChart} (hd : z.2.1 ≠ z.2.2) : extDeriv (interior (basedForm D)) z = 0 := by
  have he : interior (basedForm D) =ᶠ[𝓝 z] pull (rebasedPairs T) (interior (gluedForm D)) := by
    filter_upwards [(isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).mem_nhds hd]
      with w hw using based_interior D hw
  rw [he.extDeriv_eq]
  have hn : (rebasedPairs T z).2.1 ≠ (rebasedPairs T z).2.2 := (fiber T).injective.ne hd
  exact closed_pull (smooth_pairMap contDiff_id _).contDiffAt
    (smoothAt_pull (f := pairPolar) (gluedForm_smooth D (norm_nonneg _)
      (norm_normalize (sub_ne_zero.mpr hn.symm))) (smoothAt_pairPolar hn)) (glued_closed D hn)

theorem based_symmetric {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull swap (interior (basedForm D)) z = interior (basedForm D) z := by
  have dp := (smooth_pairMap (h := id) contDiff_id (fiberChange T)).differentiable (by simp)
  have ds := smooth_swap.differentiable (by simp)
  rw [pull_eq_at swap (based_interior D (z := swap z) hd.symm),based_interior D hd]
  exact (pull_commute _ (f := swap) (B := rebasedPairs T) (A := rebasedPairs T) (g := swap)
    rfl (ds _) (dp _) (dp _) (ds _)).trans (pull_eq_at _ (glued_symmetric D ((fiber T).injective.ne hd)))

def tangentMap (T : CutTorus) (z : PairChart) : PairChart :=
  (z.1,fiber T z.2.1,fderiv ℝ (fiber T) z.2.1 z.2.2)

theorem smooth_tangentMap (T : CutTorus) : ContDiff ℝ ∞ (tangentMap T) := by
  have hf := (fiber T).contMDiff.contDiff
  have hs := hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)
  unfold tangentMap
  fun_prop

theorem polar_boundary_commute (T : CutTorus) : rebasedPolar T ∘ boundary = boundary ∘ tangentMap T := by
  funext z
  change polarMap id (fiberChange T) (z.1,z.2.1,0,normalize z.2.2) = _
  rw [polarMap_collision]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change normalize (fderiv ℝ (fiber T) z.2.1 (normalize z.2.2)) =
    normalize (fderiv ℝ (fiber T) z.2.1 z.2.2)
  by_cases h : z.2.2 = 0
  · simp [h]
  rw [show normalize z.2.2 = ‖z.2.2‖⁻¹ • z.2.2 from rfl, map_smul, normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr h))]

theorem based_collision {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull boundary (basedForm D) z = pull (frameDirection (loop D).frame) DiskAngular.normalizedAngular z := by
  have hn : (tangentMap T z).2.2 ≠ 0 := by
    change fderiv ℝ (fiber T) z.2.1 z.2.2 ≠ 0
    rw [← d_coe]
    exact (map_ne_zero_iff (d (fiber T) z.2.1) (d (fiber T) z.2.1).injective).mpr hu
  have dt := (smooth_tangentMap T).differentiable (by simp)
  exact (pull_commute _ (polar_boundary_commute T) ((smoothAt_boundary hu).differentiableAt (by simp))
    ((smoothAt_rebasedPolar (z := boundary z) ((normalize_eq_zero_iff _).not.mpr hu)).differentiableAt (by simp))
    (dt _) ((smoothAt_boundary hn).differentiableAt (by simp))).trans
    ((pull_eq_at (tangentMap T) (glued_collision D hn)).trans
      (pull_compose _ (dt _) ((smooth_frameDirection (smooth_gluedValue D.smooth_frame)).differentiable (by simp) _)))

theorem based_exterior : ∃ R > (1:ℝ), ∀ z : PairChart, z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
    interior (basedForm D) z = pull (ExteriorChord.chord (displacement D)) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,h⟩ := glued_exterior D
  obtain ⟨r,hr,hf⟩ := fiber_fixed T
  refine ⟨R,hR,?_⟩
  intro z hd hfar
  have hfar' : R < max ‖(rebasedPairs T z).2.1‖ ‖(rebasedPairs T z).2.2‖ := by
    change R < max ‖fiber T z.2.1‖ ‖fiber T z.2.2‖
    rcases lt_max_iff.mp hfar with hl | hl
    · exact lt_max_iff.mpr (Or.inl (by rwa [hf _ (hr.trans (hR.trans hl))]))
    · exact lt_max_iff.mpr (Or.inr (by rwa [hf _ (hr.trans (hR.trans hl))]))
  have hs : ContDiff ℝ ∞ (endpointChord (gluedValue D.coord)) := by
    have hc := smooth_gluedValue D.smooth_coord
    unfold endpointChord
    fun_prop
  rw [based_interior D hd,pull_eq_at (rebasedPairs T) (h _ ((fiber T).injective.ne hd) hfar'),
    pull_compose _ ((smooth_pairMap contDiff_id _).differentiable (by simp) _) (hs.differentiable (by simp) _)]
  congr 1
  funext w
  change _ = (w.2.2 + (basedCoord D (w.1,w.2.2) - w.2.2)) - (w.2.1 + (basedCoord D (w.1,w.2.1) - w.2.1))
  simp
  rfl

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke
