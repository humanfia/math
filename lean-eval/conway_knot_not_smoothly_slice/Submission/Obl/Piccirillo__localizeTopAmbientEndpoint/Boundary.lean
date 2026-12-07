import Submission.Obl.Piccirillo__localizeTopAmbientEndpoint.Pasting

noncomputable section

namespace Submission.Obl.Piccirillo__localizeTopAmbientEndpoint

open Metric NormedSpace LeanEval.KnotTheory

private def directions (v : unitInterval × S → R3) (hv : Continuous v)
    (hn : ∀ z, v z ≠ 0) : C(unitInterval × S, S) where
  toFun z := ⟨normalize (v z), mem_sphere_zero_iff_norm.mpr (norm_normalize (hn z))⟩
  continuous_toFun := (hv.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hn z)) |>.smul hv).subtype_mk _

/-- The outer angular marking has the homotopy class of the identity. Track the directions
from the moving center, traverse the shell, then move the center back to the origin. -/
theorem boundaryHomotopy (H : TopAmbientIsotopy) {r R : ℝ} {b : S ≃ₜ S} (J : ShellChart r R b)
    (hr : 0 < r) (he : ∀ x, J.inner x = H.H 1 x) :
    ContinuousMap.Homotopic (ContinuousMap.id S) ⟨b, b.continuous⟩ := by
  have hzero : (0 : R3) ∈ ball 0 r := mem_ball_self hr
  have hp : ‖J.inner 0‖ < R :=
    mem_ball_zero_iff.mp (J.nested ⟨0, ball_subset_closedBall hzero, rfl⟩)
  have hR : 0 < R := (norm_nonneg _).trans_lt hp

  let track := directions (fun z => H.H (z.1 : ℝ) (r • (z.2 : R3)) - H.H (z.1 : ℝ) 0)
    (by
      apply Continuous.sub
      · exact H.continuous.comp (show Continuous (fun z : unitInterval × S =>
          ((z.1 : ℝ), r • (z.2 : R3))) by fun_prop)
      · exact H.continuous.comp (show Continuous (fun z : unitInterval × S =>
          ((z.1 : ℝ), (0 : R3))) by fun_prop))
    (by
      intro z
      apply sub_ne_zero.mpr
      have hi : Function.Injective (H.H (z.1 : ℝ)) :=
        Function.LeftInverse.injective (g := H.Hinv (z.1 : ℝ)) (H.inv_left _)
      exact hi.ne (smul_ne_zero hr.ne' (ne_of_mem_sphere z.2.property one_ne_zero)))
  let throughShell := directions (fun z => J.shell z - J.inner 0)
    (J.continuous_shell.sub continuous_const) (by
      intro z
      apply sub_ne_zero.mpr
      intro h
      exact (J.range_shell.subset (Set.mem_range_self z)).2 ⟨0, hzero, h.symm⟩)
  let recenter := directions (fun z => R • (b z.2 : R3) - (1 - (z.1 : ℝ)) • J.inner 0)
    (by fun_prop) (by
      intro z hz
      have hn := congrArg norm (sub_eq_zero.mp hz)
      rw [norm_radial hR.le, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr z.1.property.2)] at hn
      nlinarith [mul_nonneg z.1.property.1 (norm_nonneg (J.inner 0))])

  have first : ContinuousMap.Homotopic (ContinuousMap.id S) (track.curry 1) := by
    refine ⟨⟨track, ?_, fun _ => rfl⟩⟩
    intro u
    apply Subtype.ext
    change normalize (H.H 0 (r • (u : R3)) - H.H 0 0) = (u : R3)
    simp [H.start, normalize_smul_of_pos hr, normalize_eq_self_of_norm_eq_one (unit_norm u)]
  have second : ContinuousMap.Homotopic (track.curry 1) (throughShell.curry 1) := by
    refine ⟨⟨throughShell, ?_, fun _ => rfl⟩⟩
    intro u
    apply Subtype.ext
    change normalize (J.shell (0, u) - J.inner 0) = normalize (H.H 1 _ - H.H 1 0)
    rw [J.at_inner, he, he]
  refine (first.trans second).trans ⟨⟨recenter, ?_, ?_⟩⟩
  · intro u
    apply Subtype.ext
    change normalize (R • (b u : R3) - (1 - (0 : ℝ)) • J.inner 0) =
      normalize (J.shell (1, u) - J.inner 0)
    simp [J.at_outer]
  · intro u
    apply Subtype.ext
    change normalize (R • (b u : R3) - (1 - (1 : ℝ)) • J.inner 0) = (b u : R3)
    simp [normalize_smul_of_pos hR, normalize_eq_self_of_norm_eq_one (unit_norm (b u))]

end Submission.Obl.Piccirillo__localizeTopAmbientEndpoint
