import Mathlib

open Set Function Topology
noncomputable section
namespace Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_prime_preserving_plane_unique_fixed_point.PuncturedPlane, obligation o114, Submission/Obl/hs_prime_preserving_plane_unique_fixed_point/ExponentialLifts.lean:16-16, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o061 proof by session x0185, commit 2db2fd7,
--     Submission/Obl/hs_periodic_surface_orthogonal_chart/ExponentialLifts.lean.
--   where it stands there: namespace Submission.Obl.hs_prime_preserving_plane_unique_fixed_point | open Set Function Topology
abbrev PuncturedPlane := {z : ℂ // z ≠ 0}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_prime_preserving_plane_unique_fixed_point.planeExp, obligation o114, Submission/Obl/hs_prime_preserving_plane_unique_fixed_point/ExponentialLifts.lean:18-21, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o061 proof by session x0185, commit 2db2fd7,
--     Submission/Obl/hs_periodic_surface_orthogonal_chart/ExponentialLifts.lean.
--   where it stands there: namespace Submission.Obl.hs_prime_preserving_plane_unique_fixed_point | open Set Function Topology
/-- The exponential with the punctured plane as codomain. -/
noncomputable def planeExp : C(ℂ, PuncturedPlane) :=
  ⟨fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩,
    Complex.continuous_exp.subtype_mk _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_prime_preserving_plane_unique_fixed_point.exists_exponential_homeomorph_lift, obligation o114, Submission/Obl/hs_prime_preserving_plane_unique_fixed_point/ExponentialLifts.lean:55-79, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o061 proof by session x0185, commit 2db2fd7,
--     Submission/Obl/hs_periodic_surface_orthogonal_chart/ExponentialLifts.lean.
--   where it stands there: namespace Submission.Obl.hs_prime_preserving_plane_unique_fixed_point | open Set Function Topology
/-- A punctured-plane homeomorphism has a homeomorphic lift through the
complex exponential, with any compatible basepoint. -/
theorem exists_exponential_homeomorph_lift (h : PuncturedPlane ≃ₜ PuncturedPlane)
    (a : ℂ) (ha : planeExp a = h (planeExp 0)) :
    ∃ F : ℂ ≃ₜ ℂ, F 0 = a ∧ ∀ z, planeExp (F z) = h (planeExp z) := by
  have hcov : IsCoveringMap planeExp := Complex.isCoveringMap_exp
  obtain ⟨F, hF, _⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨h ∘ planeExp, h.continuous.comp planeExp.continuous⟩ : C(ℂ, _)) 0 a ha
  obtain ⟨G, hG, _⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨h.symm ∘ planeExp, h.symm.continuous.comp planeExp.continuous⟩ : C(ℂ, _)) a 0
    (by change planeExp 0 = h.symm (planeExp a); rw [ha, h.symm_apply_apply])
  have hFq (z : ℂ) : planeExp (F z) = h (planeExp z) := congrFun hF.2 z
  have hGq (z : ℂ) : planeExp (G z) = h.symm (planeExp z) := congrFun hG.2 z
  have hGF : (G : ℂ → ℂ) ∘ F = id := by
    apply hcov.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
      _ 0 (by simp [hF.1, hG.1])
    funext z
    simp only [comp_apply, hGq, hFq, Homeomorph.symm_apply_apply, id_eq]
  have hFG : (F : ℂ → ℂ) ∘ G = id := by
    apply hcov.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
      _ a (by simp [hF.1, hG.1])
    funext z
    simp only [comp_apply, hGq, hFq, Homeomorph.apply_symm_apply, id_eq]
  exact ⟨⟨⟨F, G, congrFun hGF, congrFun hFG⟩, F.continuous, G.continuous⟩,
    hF.1, hFq⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_prime_preserving_plane_unique_fixed_point.exponential_lift_preserves_real_ends, obligation o114, Submission/Obl/hs_prime_preserving_plane_unique_fixed_point/ExponentialEnds.lean:12-56, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o061 proof by session x0185, commit 2db2fd7,
--     Submission/Obl/hs_periodic_surface_orthogonal_chart/ExponentialEnds.lean.
--   where it stands there: namespace Submission.Obl.hs_prime_preserving_plane_unique_fixed_point | open Set Function Topology
/-- A lift of a centered plane homeomorphism through the exponential preserves
both real ends, uniformly in the imaginary coordinate. -/
theorem exponential_lift_preserves_real_ends (h : ℂ ≃ₜ ℂ) (h0 : h 0 = 0)
    (F : ℂ → ℂ) (hq : ∀ z, Complex.exp (F z) = h (Complex.exp z)) :
    ∀ R : ℝ, ∃ S : ℝ, ∀ z,
      (S ≤ z.re → R ≤ (F z).re) ∧ (z.re ≤ -S → (F z).re ≤ -R) := by
  intro R
  have hc := Metric.continuousAt_iff.mp (h.continuous.continuousAt (x := 0))
    (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨δ, hδ, hc⟩ := hc
  have hK : IsCompact (h.symm '' Metric.closedBall (0 : ℂ) (Real.exp R)) :=
    (isCompact_closedBall _ _).image h.symm.continuous
  obtain ⟨C, hC, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let S := max (Real.log (C + 1)) (-Real.log (δ / 2))
  refine ⟨S, ?_⟩
  intro z
  have hnorm : Real.exp (F z).re = ‖h (Complex.exp z)‖ := by
    rw [← Complex.norm_exp, hq]
  constructor
  · intro hz
    have hlarge : C + 1 ≤ ‖Complex.exp z‖ := by
      rw [Complex.norm_exp, ← Real.exp_log (by positivity : 0 < C + 1)]
      exact Real.exp_le_exp.mpr ((le_max_left _ _).trans hz)
    by_contra he
    have himage : h (Complex.exp z) ∈ Metric.closedBall (0 : ℂ) (Real.exp R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      rw [← hnorm]
      exact Real.exp_le_exp.mpr (le_of_lt (not_le.mp he))
    have hb := hbound (Complex.exp z) ⟨h (Complex.exp z), himage, h.symm_apply_apply _⟩
    linarith
  · intro hz
    have hsmall : ‖Complex.exp z‖ < δ := by
      have hzlog : z.re ≤ Real.log (δ / 2) := by
        have := le_max_right (Real.log (C + 1)) (-Real.log (δ / 2))
        dsimp [S] at hz
        linarith
      calc
        ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
        _ ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr hzlog
        _ = δ / 2 := Real.exp_log (by positivity)
        _ < δ := by linarith
    have hh := hc (show dist (Complex.exp z) 0 < δ by simpa using hsmall)
    have hh' : ‖h (Complex.exp z)‖ < Real.exp (-R) := by simpa [h0] using hh
    rw [← hnorm] at hh'
    exact (Real.exp_lt_exp.mp hh').le

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_prime_preserving_plane_unique_fixed_point.bounded_im_displacement_on_strip, obligation o114, Submission/Obl/hs_prime_preserving_plane_unique_fixed_point/ProperAverage.lean:14-42, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o061 proof by session x0185, commit 2db2fd7,
--     Submission/Obl/hs_periodic_surface_orthogonal_chart/ProperAverage.lean.
--   where it stands there: namespace Submission.Obl.hs_prime_preserving_plane_unique_fixed_point | open Set Function Topology | open scoped unitInterval
/-- A continuous map commuting with a vertical translation has bounded
vertical displacement on every bounded horizontal strip. -/
theorem bounded_im_displacement_on_strip (f : C(ℂ, ℂ)) (P : ℝ) (hP : 0 < P)
    (hshift : ∀ z, f (z + P * Complex.I) = f z + P * Complex.I) (S : ℝ) :
    ∃ B ≥ 0, ∀ z, |z.re| ≤ S → |(f z).im - z.im| ≤ B := by
  let d : ℝ × ℝ → ℝ := fun q => (f (q.1 + q.2 * Complex.I)).im - q.2
  have hd : Continuous d := by fun_prop
  have hcompact : IsCompact (d '' (Icc (-S) S ×ˢ Icc 0 P)) :=
    (isCompact_Icc.prod isCompact_Icc).image hd
  obtain ⟨B, hBpos, hB⟩ := hcompact.isBounded.exists_pos_norm_le
  refine ⟨B, hBpos.le, ?_⟩
  intro z hz
  have hper : Periodic (fun t : ℝ => d (z.re, t)) P := by
    intro t
    dsimp [d]
    have he : (z.re : ℂ) + (t + P) * Complex.I =
        ((z.re : ℂ) + t * Complex.I) + P * Complex.I := by ring
    rw [Complex.ofReal_add, he, hshift]
    simp
  have hmem : d (z.re, z.im) ∈ (fun t : ℝ => d (z.re, t)) '' Icc 0 P := by
    have he := hper.image_uIcc (ne_of_gt hP) 0
    simp only [zero_add, uIcc_of_le hP.le] at he
    rw [he]
    exact mem_range_self _
  obtain ⟨t, ht, htz⟩ := hmem
  have hbound := hB (d (z.re, t)) ⟨(z.re, t), ⟨abs_le.mp hz, ht⟩, rfl⟩
  dsimp only at htz
  rw [htz] at hbound
  simpa [d, Complex.re_add_im] using hbound

theorem centered_lift (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ∃ F : ℂ ≃ₜ ℂ, F 0 = 0 ∧ ∀ z, (F z).exp = f z.exp := by
  let g : PuncturedPlane ≃ₜ PuncturedPlane :=
    f.subtype (fun x => show x ≠ 0 ↔ f x ≠ 0 by rw [← h0, f.injective.ne_iff, h0])
  obtain ⟨F, hF0, hF⟩ := exists_exponential_homeomorph_lift g 0 (Subtype.ext (by
    change Complex.exp 0 = f (Complex.exp 0)
    simp [h1]))
  exact ⟨F, hF0, fun z => congrArg Subtype.val (hF z)⟩

end Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy
