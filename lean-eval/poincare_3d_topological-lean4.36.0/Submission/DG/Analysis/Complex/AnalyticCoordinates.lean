-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homeomorph/AffinePeriodicCompression.lean, DifferentialGeometry/Topology/LoopSpace/RadialHomeomorphism/AngularCompression.lean, DifferentialGeometry/Analysis/Complex/AnalyticCoordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.LoopSpace.PeriodicExtension
import Submission.DG.Topology.Homeomorph.AffinePeriodic
import Submission.DG.Topology.LoopSpace.RadialHomeomorphism.Plane
import Submission.DG.Topology.LoopSpace.AffineLift
import Submission.DG.Topology.LoopSpace.RadialHomeomorphism
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Conformal
import Submission.DG.Analysis.Complex.LocalPower

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homeomorph/AffinePeriodicCompression.lean ======
section


section

noncomputable section
open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem exists_affinePeriodic_homeomorph_eq_mul_on_Icc
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ (F : ℝ ≃ₜ ℝ) (L : ℝ≥0),
      (∀ t, F (t + 1) = F t + 1) ∧ LipschitzWith 4 F ∧ LipschitzWith L F.symm ∧
      ∀ t ∈ Icc (0 : ℝ) (3 / 4), F t = q * t := by
  let P := fun t : ℝ => q * t + 4 * (1 - q) * max (t - 3 / 4) 0
  have hPc : Continuous P := by fun_prop
  have hP0 : P 0 = 0 := by norm_num [P]
  have hP1 : P 1 = 1 := by norm_num [P]; ring
  obtain ⟨G, hGc, hG⟩ := AddConstMap.exists_continuous_extension_Icc 0 hPc.continuousOn
    (by rw [zero_add, hP0, hP1, zero_add])
  have hGp (t : ℝ) : G (t + 1) = G t + 1 := G.map_add_const' t
  have hslope {x y : ℝ} (hxy : x ≤ y) :
      q * (y - x) ≤ P y - P x ∧ P y - P x ≤ 4 * (y - x) := by
    have hmax : 0 ≤ max (y - 3 / 4) 0 - max (x - 3 / 4) 0 :=
      sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
    have hmax' : max (y - 3 / 4) 0 - max (x - 3 / 4) 0 ≤ y - x := by
      rcases le_or_gt y (3 / 4) with hy | hy
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        linarith
      · rcases le_or_gt x (3 / 4) with hx | hx
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          linarith
        · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
          linarith
    dsimp only [P]
    constructor <;> nlinarith
  let H : AddConstMap ℝ ℝ 1 (1 - q) :=
    ⟨fun t => G t - q * t, fun t => by rw [hGp]; ring⟩
  have hHm : Monotone H := (AddConstMapClass.monotone_iff_Icc
    (f := H) (by norm_num : (0 : ℝ) < 1) 0).mpr (by
      intro x hx y hy hxy
      change G x - q * x ≤ G y - q * y
      rw [hG hx, hG hy]
      have hh := (hslope hxy).1
      linarith)
  let J : AddConstMap ℝ ℝ 1 3 :=
    ⟨fun t => 4 * t - G t, fun t => by rw [hGp]; ring⟩
  have hJm : Monotone J := (AddConstMapClass.monotone_iff_Icc
    (f := J) (by norm_num : (0 : ℝ) < 1) 0).mpr (by
      intro x hx y hy hxy
      change 4 * x - G x ≤ 4 * y - G y
      rw [hG hx, hG hy]
      have hh := (hslope hxy).2
      linarith)
  have hlo (x y : ℝ) (hxy : x ≤ y) : q * (y - x) ≤ G y - G x := by
    have hh := hHm hxy
    change G x - q * x ≤ G y - q * y at hh
    linarith
  have hhi (x y : ℝ) (hxy : x ≤ y) : G y - G x ≤ 4 * (y - x) := by
    have hh := hJm hxy
    change 4 * x - G x ≤ 4 * y - G y at hh
    linarith
  have hgm : Monotone G := fun x y hxy => by
    have hh := hlo x y hxy
    nlinarith
  have hLip : LipschitzWith 4 G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rcases le_total x y with hxy | hyx
    · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
        abs_of_nonpos (sub_nonpos.mpr (hgm hxy)), neg_sub, NNReal.coe_ofNat] using hhi x y hxy
    · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx),
        abs_of_nonneg (sub_nonneg.mpr (hgm hyx)), NNReal.coe_ofNat] using hhi y x hyx
  obtain ⟨F, L, hF, hL⟩ := exists_homeomorph_affinePeriodic_of_lowerSlope hGc hGp hq hlo
  refine ⟨F, L, fun t => by rw [hF, hGp, hF], ?_, hL, ?_⟩
  · exact (funext hF : (F : ℝ → ℝ) = G).symm ▸ hLip
  · intro t ht
    rw [hF, hG (show t ∈ Icc (0 : ℝ) (0 + 1) from ⟨ht.1, by linarith [ht.2]⟩)]
    have hmax : max (t - 3 / 4) 0 = 0 := max_eq_right (by linarith [ht.2])
    simp only [P, hmax, mul_zero, add_zero]

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/AffinePeriodicCompression.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/RadialHomeomorphism/AngularCompression.lean ======
section


section

noncomputable section
open Set
open scoped NNReal

namespace DifferentialGeometry.Topology
open DifferentialGeometry.Analysis

theorem exists_radial_homeomorph_compresses_circle_arc
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ (∀ z, ‖e z‖ = ‖z‖) ∧
      ∀ t ∈ Icc (0 : ℝ) (3 / 4), ∀ r : ℝ, 0 < r →
        e (r • (AddCircle.toCircle (t : loopCircle) : ℂ)) =
          r • (AddCircle.toCircle ((q * t : ℝ) : loopCircle) : ℂ) := by
  obtain ⟨F, L, hFp, hF, hFi, hFt⟩ := exists_affinePeriodic_homeomorph_eq_mul_on_Icc hq hq1
  let κ := affineCircleHomeomorph F hFp
  obtain ⟨hκ, hκi⟩ := affineCircleHomeomorph_lipschitz F hFp hF hFi
  obtain ⟨K, hK⟩ := geometricCircleHomeomorph_lipschitz κ hκ
  obtain ⟨L', hL'⟩ := geometricCircleHomeomorph_lipschitz κ.symm hκi
  rw [← geometricCircleHomeomorph_symm] at hL'
  let e := radialHomeomorph (geometricCircleHomeomorph κ) hK hL'
  refine ⟨e, radialExtension_zero _, radialHomeomorph_norm _ _ _, ?_⟩
  intro t ht r hr
  change radialExtension (geometricCircleHomeomorph κ)
    (r • (AddCircle.toCircle (t : loopCircle) : ℂ)) = _
  rw [radialExtension, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le,
    radialDirection_pos_smul hr, geometricCircleHomeomorph_boundary]
  change r • (AddCircle.toCircle (affineCircleHomeomorph F hFp (t : loopCircle)) : ℂ) = _
  rw [show affineCircleHomeomorph F hFp (t : loopCircle) = (F t : loopCircle) from rfl,
    hFt t ht]

end DifferentialGeometry.Topology

end

end

section

noncomputable section
open Set

namespace DifferentialGeometry.Topology

private theorem coe_toCircle_zero : (AddCircle.toCircle (0 : loopCircle) : ℂ) = 1 := by simp

private theorem coe_toCircle_quarter :
    (AddCircle.toCircle ((1 / 4 : ℝ) : loopCircle) : ℂ) = Complex.I := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  norm_num
  have he : (2 * (Real.pi : ℂ) * (1 / 4)) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [he, Complex.exp_pi_div_two_mul_I]

private theorem coe_toCircle_half :
    (AddCircle.toCircle ((1 / 2 : ℝ) : loopCircle) : ℂ) = -1 := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  norm_num
  have he : (2 * (Real.pi : ℂ) * (1 / 2)) * Complex.I =
      Real.pi * Complex.I := by ring
  rw [he, Complex.exp_pi_mul_I]

private theorem coe_toCircle_three_quarters :
    (AddCircle.toCircle ((3 / 4 : ℝ) : loopCircle) : ℂ) = -Complex.I := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  norm_num
  have he : (2 * (Real.pi : ℂ) * (3 / 4)) * Complex.I =
      Real.pi * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [he, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]

private theorem pow_coe_toCircle_scaled
    {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    (AddCircle.toCircle (((2 / (m : ℝ)) * t : ℝ) : loopCircle) : ℂ) ^ m =
      Complex.exp ((4 * Real.pi * t : ℝ) * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  push_cast
  field_simp
  ring

private theorem scaled_angle_half :
    Complex.exp ((4 * Real.pi * (1 / 2) : ℝ) * Complex.I) = 1 := by
  have he : ((4 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I := by push_cast; ring
  rw [he, Complex.exp_two_pi_mul_I]

private theorem scaled_angle_quarter :
    Complex.exp ((4 * Real.pi * (1 / 4) : ℝ) * Complex.I) = -1 := by
  have he : ((4 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I := by push_cast; ring
  rw [he, Complex.exp_pi_mul_I]

private theorem scaled_angle_three_quarters :
    Complex.exp ((4 * Real.pi * (3 / 4) : ℝ) * Complex.I) = -1 := by
  have he : ((4 * Real.pi * (3 / 4) : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I + Real.pi * Complex.I := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

theorem exists_homeomorph_with_alternating_power_rays {m : ℕ} (hm : 2 ≤ m) :
    ∃ e : (ℝ × ℝ) ≃ₜ ℂ, e 0 = 0 ∧
      (∀ t : ℝ, t ≠ 0 → 0 < (e (t, 0) ^ m).re) ∧
      ∀ t : ℝ, t ≠ 0 → (e (0, t) ^ m).re < 0 := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨e, he0, _, he⟩ := exists_radial_homeomorph_compresses_circle_arc
    (div_pos (by norm_num : (0 : ℝ) < 2) hmR)
    ((div_le_one hmR).mpr (by exact_mod_cast hm))
  let E := Complex.equivRealProdCLM.symm.toHomeomorph.trans e
  have hE (x y : ℝ) : E (x, y) = e ((x : ℂ) + (y : ℂ) * Complex.I) := by
    change e (Complex.equivRealProdCLM.symm (x, y)) = _
    rw [Complex.equivRealProdCLM_symm_apply]
  refine ⟨E, ?_, ?_, ?_⟩
  · change E (0, 0) = 0
    simpa only [hE, Complex.ofReal_zero, zero_mul, add_zero] using he0
  · intro t ht
    rcases lt_or_gt_of_ne ht with ht | ht
    · have hh := he (1 / 2) (by constructor <;> norm_num) (-t) (by linarith)
      rw [coe_toCircle_half] at hh
      have he' : E (t, 0) = e ((-t) • (-1 : ℂ)) := by rw [hE]; simp [Complex.real_smul]
      rw [he', hh, Complex.real_smul, mul_pow, pow_coe_toCircle_scaled hm0]
      rw [scaled_angle_half, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact pow_pos (by linarith : 0 < -t) m
    · have hh := he 0 (by constructor <;> norm_num) t ht
      simp only [QuotientAddGroup.mk_zero, coe_toCircle_zero, mul_zero] at hh
      have he' : E (t, 0) = e (t • (1 : ℂ)) := by rw [hE]; simp
      rw [he', hh, Complex.real_smul, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact pow_pos ht m
  · intro t ht
    rcases lt_or_gt_of_ne ht with ht | ht
    · have hh := he (3 / 4) (by constructor <;> norm_num) (-t) (by linarith)
      rw [coe_toCircle_three_quarters] at hh
      have he' : E (0, t) = e ((-t) • (-Complex.I)) := by rw [hE]; simp [Complex.real_smul]
      rw [he', hh, Complex.real_smul, mul_pow, pow_coe_toCircle_scaled hm0]
      rw [scaled_angle_three_quarters, mul_neg_one, Complex.neg_re,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      exact neg_neg_of_pos (pow_pos (by linarith : 0 < -t) m)
    · have hh := he (1 / 4) (by constructor <;> norm_num) t ht
      rw [coe_toCircle_quarter] at hh
      have he' : E (0, t) = e (t • Complex.I) := by rw [hE]; simp [Complex.real_smul]
      rw [he', hh, Complex.real_smul, mul_pow, pow_coe_toCircle_scaled hm0]
      rw [scaled_angle_quarter, mul_neg_one, Complex.neg_re,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      exact neg_neg_of_pos (pow_pos ht m)

end DifferentialGeometry.Topology

end

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/RadialHomeomorphism/AngularCompression.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/AnalyticCoordinates.lean ======
section


section

noncomputable section
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eqOn_const_of_locally_analytic_coordinates
    {X : Type*} [TopologicalSpace X] {Ω : Set X} (hΩ : IsPreconnected Ω) {f : X → ℂ}
    (hcharts : ∀ p ∈ Ω, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ AnalyticOnNhd ℂ (fun z => f (e.symm z)) e.target)
    {p : X} (hp : p ∈ Ω) {c : ℂ} (hfp : ∀ᶠ x in 𝓝 p, f x = c) :
    EqOn f (fun _ => c) Ω := by
  let S := {x | ∀ᶠ y in 𝓝 x, f y = c}
  have hS : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hclose : closure S ∩ Ω ⊆ S := by
    rintro x ⟨hxcl, hxΩ⟩
    obtain ⟨e, hxe, heA⟩ := hcharts x hxΩ
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hxe)
    let U := e.source ∩ e ⁻¹' Metric.ball (e x) r
    have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hxU : x ∈ U := ⟨hxe, Set.mem_preimage.mpr (Metric.mem_ball_self hr)⟩
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp hxcl U hU hxU
    have heyp : e y ∈ Metric.ball (e x) r := hyU.2
    have heyt : e y ∈ e.target := e.map_source hyU.1
    have hnear : ∀ᶠ z in 𝓝 (e y), f (e.symm z) = c := by
      have hs : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
        have hh := e.symm.continuousAt heyt
        change Tendsto e.symm (𝓝 (e y)) (𝓝 (e.symm (e y))) at hh
        rwa [e.left_inv hyU.1] at hh
      exact hs.eventually hyS
    have heq : EqOn (fun z => f (e.symm z)) (fun _ => c) (Metric.ball (e x) r) :=
      (heA.mono hrsub).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (e x) r).isPreconnected heyp hnear
    change ∀ᶠ z in 𝓝 x, f z = c
    filter_upwards [hU.mem_nhds hxU] with z hz
    have hh := heq hz.2
    simpa only [e.left_inv hz.1] using hh
  have hsub := hΩ.subset_of_closure_inter_subset hS (show (Ω ∩ S).Nonempty from ⟨p, hp, hfp⟩)
    hclose
  exact fun x hx => (hsub hx).self_of_nhds

theorem not_eventually_const_of_locally_analytic_coordinates
    {X : Type*} [TopologicalSpace X] {Ω : Set X} (hΩ : IsPreconnected Ω) {f : X → ℂ}
    (hcharts : ∀ p ∈ Ω, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ AnalyticOnNhd ℂ (fun z => f (e.symm z)) e.target)
    (hnon : ¬ ∃ c : ℂ, EqOn f (fun _ => c) Ω) {p : X} (hp : p ∈ Ω) :
    ¬ ∀ᶠ x in 𝓝 p, f x = f p := by
  intro hlocal
  exact hnon ⟨f p, eqOn_const_of_locally_analytic_coordinates hΩ hcharts hp hlocal⟩

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis
open DifferentialGeometry.Topology

theorem exists_alternating_cross_of_analytic_critical_point
    {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    (hnon : ¬ ∀ᶠ z in 𝓝 p, f z = f p) (hcrit : deriv f p = 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      (0 : ℝ × ℝ) ∈ e.source ∧ e (0, 0) = p ∧
      ∃ η : ℝ, 0 < η ∧
        (∀ t : ℝ, 0 < |t| → |t| < η → (f p).re < (f (e (t, 0))).re) ∧
        ∀ t : ℝ, 0 < |t| → |t| < η → (f (e (0, t))).re < (f p).re := by
  obtain ⟨m, φ, hm, hp, hφp, _, _, hφ⟩ :=
    Complex.exists_local_homeomorph_pow_of_analytic_deriv_eq_zero hf hnon hcrit
  obtain ⟨A, hA0, hAp, hAn⟩ := exists_homeomorph_with_alternating_power_rays hm
  let e := A.toOpenPartialHomeomorph.trans φ.symm
  have h0 : (0 : ℂ) ∈ φ.target := hφp ▸ φ.map_source hp
  have he0 : (0 : ℝ × ℝ) ∈ e.source := by
    refine ⟨mem_univ _, ?_⟩
    change A 0 ∈ φ.target
    rwa [hA0]
  have hep : e (0, 0) = p := by
    change φ.symm (A 0) = p
    rw [hA0, ← hφp, φ.left_inv hp]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, (t, 0) ∈ e.source ∧ (0, t) ∈ e.source := by
    have h₁ : Continuous (fun t : ℝ => (t, (0 : ℝ))) := continuous_id.prodMk continuous_const
    have h₂ : Continuous (fun t : ℝ => ((0 : ℝ), t)) := continuous_const.prodMk continuous_id
    exact ((h₁.tendsto 0).eventually (e.open_source.mem_nhds he0)).and
      ((h₂.tendsto 0).eventually (e.open_source.mem_nhds he0))
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨e, he0, hep, η, hη, ?_, ?_⟩
  · intro t ht htr
    have hs := (hηsub (by simpa only [dist_zero_right, Real.norm_eq_abs] using htr)).1
    have hAt : A (t, 0) ∈ φ.target := hs.2
    have hh := hφ (φ.symm (A (t, 0))) (φ.map_target hAt)
    rw [φ.right_inv hAt] at hh
    change (f p).re < (f (φ.symm (A (t, 0)))).re
    rw [hh, Complex.add_re]
    exact lt_add_of_pos_right _ (hAp t (abs_pos.mp ht))
  · intro t ht htr
    have hs := (hηsub (by simpa only [dist_zero_right, Real.norm_eq_abs] using htr)).2
    have hAt : A (0, t) ∈ φ.target := hs.2
    have hh := hφ (φ.symm (A (0, t))) (φ.map_target hAt)
    rw [φ.right_inv hAt] at hh
    change (f (φ.symm (A (0, t)))).re < (f p).re
    rw [hh, Complex.add_re]
    exact add_lt_of_neg_right _ (hAn t (abs_pos.mp ht))

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_alternating_cross_in_analytic_coordinates
    {Ω : Set ℂ} (hΩ : IsPreconnected Ω) {f : ℂ → ℂ}
    (hcharts : ∀ p ∈ Ω, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ AnalyticOnNhd ℂ (fun z => f (e.symm z)) e.target)
    (hnon : ¬ ∃ c : ℂ, EqOn f (fun _ => c) Ω)
    {p : ℂ} (hp : p ∈ Ω) (hf : DifferentiableAt ℝ f p) (hcrit : fderiv ℝ f p = 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hep : p ∈ e.source)
    (heA : AnalyticAt ℂ (fun z => f (e.symm z)) (e p))
    (hei : DifferentiableAt ℝ e.symm (e p)) :
    ∃ E : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      (0 : ℝ × ℝ) ∈ E.source ∧ E (0, 0) = p ∧
      ∃ η : ℝ, 0 < η ∧
        (∀ t : ℝ, 0 < |t| → |t| < η → (f p).re < (f (E (t, 0))).re) ∧
        ∀ t : ℝ, 0 < |t| → |t| < η → (f (E (0, t))).re < (f p).re := by
  let H := fun z => f (e.symm z)
  have hHp : H (e p) = f p := congrArg f (e.left_inv hep)
  have hnonH : ¬ ∀ᶠ z in 𝓝 (e p), H z = H (e p) := by
    intro heq
    have hne := not_eventually_const_of_locally_analytic_coordinates hΩ hcharts hnon hp
    apply hne
    have hec := e.continuousAt hep
    have hh := hec.tendsto.eventually heq
    filter_upwards [hh, e.open_source.mem_nhds hep] with z hz hze
    simpa only [H, e.left_inv hze, hHp] using hz
  have hf' : DifferentiableAt ℝ f (e.symm (e p)) := by rwa [e.left_inv hep]
  have hHd : fderiv ℝ H (e p) = 0 := by
    have hh := (hf'.hasFDerivAt.comp (e p) hei.hasFDerivAt).fderiv
    change fderiv ℝ H (e p) = _ at hh
    rw [hh, e.left_inv hep, hcrit, ContinuousLinearMap.zero_comp]
  have hHdiff : DifferentiableAt ℝ H (e p) := hf'.comp (e p) hei
  have hHcrit : deriv H (e p) = 0 := by
    rw [complexOfReal_deriv hHdiff (by rw [hHd]; simp), hHd, zero_apply]
  obtain ⟨E, hE0, hEp, η, hη, hpos, hneg⟩ :=
    exists_alternating_cross_of_analytic_critical_point heA hnonH hHcrit
  let T := E.trans e.symm
  have hT0 : (0 : ℝ × ℝ) ∈ T.source := by
    refine ⟨hE0, ?_⟩
    change E (0, 0) ∈ e.target
    rw [hEp]
    exact e.map_source hep
  have hTp : T (0, 0) = p := by
    change e.symm (E (0, 0)) = p
    rw [hEp, e.left_inv hep]
  refine ⟨T, hT0, hTp, η, hη, ?_, ?_⟩
  · intro t ht htr
    change (f p).re < (f (e.symm (E (t, 0)))).re
    simpa only [H, hHp] using hpos t ht htr
  · intro t ht htr
    change (f (e.symm (E (0, t)))).re < (f p).re
    simpa only [H, hHp] using hneg t ht htr

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/AnalyticCoordinates.lean ======
