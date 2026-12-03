/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ChainRigidity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ChainTangent
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshMinimality
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedPath

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set Filter MeasureTheory Topology
open Submission.Lib.BR3RateModel

/-- The accepted singular-variation rigidity theorem also applies when
the selected path is specified only at positive times. -/
theorem matched_aspect_rigidity_Ioc {e : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hmono : MonotoneOn (fun u => e u + u) (Ioc 0 1)) (hend : e 1 = m)
    (hlower : ∀ u ∈ Ioc (0 : ℝ) 1, m * u ≤ e u)
    (hderiv : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      DifferentiableAt ℝ e u ∧ m ≤ deriv e u) :
    ∀ u ∈ Ioc (0 : ℝ) 1, e u = m * u := by
  let e' : ℝ → ℝ := fun u => if 0 < u then e u else 0
  have heq (u : ℝ) (hu : 0 < u) : e' =ᶠ[𝓝 u] e := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    simp only [e', if_pos hv]
  have hmono' : MonotoneOn (fun u => e' u + u) (Icc 0 1) := by
    intro u hu v hv huv
    by_cases hu0 : 0 < u
    · have hv0 := hu0.trans_le huv
      simpa only [e', if_pos hu0, if_pos hv0] using hmono ⟨hu0, hu.2⟩ ⟨hv0, hv.2⟩ huv
    · have huz : u = 0 := le_antisymm (le_of_not_gt hu0) hu.1
      subst u
      by_cases hv0 : 0 < v
      · have hlow := hlower v ⟨hv0, hv.2⟩
        have hmul := mul_nonneg hm hv0.le
        simp only [e', lt_self_iff_false, ite_false, zero_add, if_pos hv0]
        linarith only [hlow, hmul, hv0]
      · have hvz : v = 0 := le_antisymm (le_of_not_gt hv0) hv.1
        subst v
        exact le_rfl
  have hlow' : ∀ u ∈ Icc (0 : ℝ) 1, m * u ≤ e' u := by
    intro u hu
    by_cases hu0 : 0 < u
    · simpa only [e', if_pos hu0] using hlower u ⟨hu0, hu.2⟩
    · have huz : u = 0 := le_antisymm (le_of_not_gt hu0) hu.1
      subst u
      simp [e']
  have hderiv' : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      DifferentiableAt ℝ e' u ∧ m ≤ deriv e' u := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioo] with u hu hmem
    have he := heq u hmem.1
    refine ⟨hu.1.congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq]
    exact hu.2
  have hmatch := Submission.Lib.BR3DepthProfiles.matched_aspect_rigidity hmono'
    (by simpa only [e', if_pos (by norm_num : (0 : ℝ) < 1)] using hend) hlow' hderiv'
  intro u hu
  simpa only [e', if_pos hu.1] using hmatch u ⟨hu.1.le, hu.2⟩

theorem positiveDenseTimes_dyadic : PositiveDenseTimes dyadicTimeDomain := by
  intro r t hr hrt ht
  obtain ⟨q, hq⟩ := exists_dyadic_between hr.le hrt ht
  exact ⟨dyadicIndexTime q, mem_range_self q, hq⟩

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

theorem matched_of_chain_minimality (hm : 0 < m) {C : ℝ} (hC : 0 ≤ C)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (hchain : ChainAspectLowerBound dyadicTimeDomain P.b P.a m C) :
    ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u := by
  have hba : ∀ᵐ u ∂volume, DifferentiableAt ℝ P.b u := by
    filter_upwards [P.b_antitone.neg.ae_differentiableAt] with u hu
    have hh := hu.neg
    change DifferentiableAt ℝ (fun v => -(-P.b v)) u at hh
    simpa only [neg_neg] using hh
  have haa : ∀ᵐ u ∂volume, DifferentiableAt ℝ P.a u := by
    filter_upwards [P.a_time_monotone.ae_differentiableAt] with u hu
    have hh := hu.sub (differentiableAt_id (𝕜 := ℝ))
    change DifferentiableAt ℝ (fun v => (P.a v + v) - v) u at hh
    simpa only [add_sub_cancel_right] using hh
  apply matched_aspect_rigidity_Ioc hm.le
  · intro u hu v hv huv
    have h₁ := P.a_time_monotone huv
    have h₂ := P.b_antitone huv
    nlinarith only [h₁, h₂]
  · rw [P.terminal.1, P.terminal.2, sub_zero]
  · exact P.aspect_lower Hbelow
  · filter_upwards [ae_restrict_of_ae hba, ae_restrict_of_ae haa,
      ae_restrict_mem measurableSet_Ioo] with u hbu hau hu
    have he : 0 < P.a u - P.b u :=
      lt_of_lt_of_le (mul_pos hm hu.1) (P.aspect_lower Hbelow u ⟨hu.1, hu.2.le⟩)
    have hh := chain_aspect_slope_ge positiveDenseTimes_dyadic hchain hC hm hu he
      hbu.hasDerivAt hau.hasDerivAt
    refine ⟨hau.sub hbu, ?_⟩
    change m ≤ deriv (P.a - P.b) u
    rw [(hau.hasDerivAt.sub hbu.hasDerivAt).deriv]
    exact hh

/-- Matching and the original nesting inequalities give a global
Lipschitz extension of the selected minimum-depth path. -/
theorem lipschitz_extension_of_match (hm : 0 ≤ m)
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u) :
    ∃ b' : ℝ → ℝ, LipschitzWith (⟨1 + m, by linarith⟩ : NNReal) b' ∧
      EqOn P.b b' (Ioc 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b' u ∧ b' u + (1 + m) * u ≤ 1 + m) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ -deriv b' u ∧ -deriv b' u ≤ 1 + m) := by
  have hinc {r t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (hrt : r ≤ t) :
      0 ≤ P.b r - P.b t ∧ P.b r - P.b t ≤ (1 + m) * (t - r) := by
    have hb := P.b_antitone hrt
    have ha := P.a_time_monotone hrt
    have hmr := hmatch r hr
    have hmt := hmatch t ht
    constructor <;> nlinarith only [hb, ha, hmr, hmt]
  have hlip : LipschitzOnWith (⟨1 + m, by linarith⟩ : NNReal) P.b (Ioc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr t ht
    rcases le_total r t with hrt | htr
    · have hh := hinc hr ht hrt
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hh.1, abs_of_nonpos (sub_nonpos.mpr hrt)]
      change P.b r - P.b t ≤ (1 + m) * -(r - t)
      nlinarith only [hh.2]
    · have hh := hinc ht hr htr
      rw [dist_comm (P.b r), dist_comm r, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg hh.1, abs_of_nonpos (sub_nonpos.mpr htr)]
      change P.b t - P.b r ≤ (1 + m) * -(t - r)
      nlinarith only [hh.2]
  obtain ⟨b', hblip, heq⟩ := hlip.extend_real
  have hanti : AntitoneOn b' (Ioo 0 1) := by
    intro u hu v hv huv
    rw [← heq ⟨hu.1, hu.2.le⟩, ← heq ⟨hv.1, hv.2.le⟩]
    exact P.b_antitone huv
  refine ⟨b', hblip, heq, ?_, ?_⟩
  · intro u hu
    rw [← heq ⟨hu.1, hu.2.le⟩]
    have hh := P.bounds u ⟨hu.1, hu.2.le⟩
    have hm := hmatch u ⟨hu.1, hu.2.le⟩
    exact ⟨hh.1, by nlinarith only [hh.2.2, hm]⟩
  · intro u hu
    have hsign := hanti.derivWithin_nonpos (x := u)
    rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu)] at hsign
    have hn : |deriv b' u| ≤ 1 + m := by simpa using! norm_deriv_le_of_lipschitz hblip (x₀ := u)
    exact ⟨neg_nonneg.mpr hsign, (neg_le_abs _).trans hn⟩

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
