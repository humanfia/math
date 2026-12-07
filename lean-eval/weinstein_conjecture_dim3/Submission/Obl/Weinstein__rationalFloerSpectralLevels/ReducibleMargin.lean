import Submission.Lib.FramedFloerTransport
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.GradingLimits
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.ReducibleEndpoint

/-! Adapted from the o028 split by x0061/x0106, commit e62667c.

Derivation of a signed reducible cutoff from the abelian grading estimate. -/

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedFloerTransport Submission.Obl.Weinstein__hessianSpectralWindows
open Filter Set
open scoped Manifold ContDiff Topology

private theorem scaled_rpow_tendsto {p : ℝ} (C : ℝ) (hp : p < 2) :
    Tendsto (fun r : ℝ => C * r ^ p / r ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).const_mul C
  simp only [mul_zero, neg_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Real.rpow_sub hr, Real.rpow_two, mul_div_assoc]

private theorem quadratic_dominates {A p : ℝ} (hA : 0 < A) (hp : p < 2)
    (b B D C : ℝ) :
    ∀ᶠ r : ℝ in atTop, |b| * (B + D * r ^ (3 / 2 : ℝ)) + C * r ^ p < A * r ^ 2 := by
  have h := ((scaled_rpow_tendsto (|b| * B) (p := 0) (by norm_num)).add
    (scaled_rpow_tendsto (|b| * D) (p := 3/2) (by norm_num))).add (scaled_rpow_tendsto C hp)
  simp only [Real.rpow_zero, mul_one, add_zero] at h
  filter_upwards [h.eventually_lt_const hA, eventually_gt_atTop (0 : ℝ)] with r hr hr₀
  apply (div_lt_iff₀ (sq_pos_of_pos hr₀)).mp
  simpa only [mul_add, ← mul_assoc, add_div] using hr

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

/-- The comparison coefficient fixes the sign before the integer bound is chosen. -/
theorem exists_reducible_margin :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ B : ℤ, ∃ T : ℝ, 1 ≤ T ∧
      ∀ r > T, ReducibleMargin g h r e B := by
  obtain ⟨U, K, J, A, D, T₀, hU, hK, hJ, hA, _, hred⟩ :=
    reducible_gauge_and_endpoint_band g h
  obtain ⟨T₁, b, C, p, hb, _, hp, hab⟩ :=
    Weinstein.abelianDiracGradingAsymptotic E H I M a c g U K J hU hK hJ
  let e : ℤ := if 0 < b then 1 else -1
  have he : e = 1 ∨ e = -1 := by dsimp only [e]; split <;> simp
  have heb : |b| * (e : ℝ) = b := by
    by_cases hpos : 0 < b
    · simp [e, hpos, abs_of_pos hpos]
    · simp [e, hpos, abs_of_nonpos (le_of_not_gt hpos)]
  refine ⟨e, he, fun B => ?_⟩
  obtain ⟨S, hS⟩ := eventually_atTop.mp (quadratic_dominates hA hp b B D C)
  refine ⟨max (max 1 T₀) (max S T₁), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro r hr u hu hzero
  have hleft := (max_lt_iff.mp hr).1
  have hright := (max_lt_iff.mp hr).2
  obtain ⟨hr₁, hr₀⟩ := max_lt_iff.mp hleft
  obtain ⟨hrS, hrT⟩ := max_lt_iff.mp hright
  obtain ⟨j, hj⟩ := smooth_grading_exists g r u hu.1
  obtain ⟨hrank, P, hdP, hP, hmag, hder, hpair, hgrade⟩ :=
    hred r u j hr₀.le hr₁.le hu hzero hj
  have herror := (abs_le.mp (hab r P u.curvature j hrT.le hr₁.le hdP hP hmag hder hgrade)).2
  have hrank' := mul_le_mul_of_nonneg_left (add_le_add_right hrank (B : ℝ)) (abs_nonneg b)
  have hstrict : |b| * ((B : ℝ) + windowRank g r u 1 1) < |b| * ((e : ℝ) * j) := by
    rw [← mul_assoc, heb]
    linarith [hS r hrS.le]
  refine ⟨j, hj, ?_⟩
  exact_mod_cast (mul_lt_mul_iff_right₀ (abs_pos.mpr hb)).mp hstrict

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
