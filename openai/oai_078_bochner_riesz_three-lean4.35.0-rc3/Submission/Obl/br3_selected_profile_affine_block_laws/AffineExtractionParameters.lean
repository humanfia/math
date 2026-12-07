import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedBlockTestProfiles
import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedParameterBounds
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionTime

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)

include hγ hγ1 hβ hm Hbase Hbelow

/-- Each actual time-prefix test has its original homogeneous exponent,
bounded below by the increment of the selected time profile in block units. -/
theorem exists_time_prefix_center_lower {i v w h : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (hvw : v ≤ w) (hh : 0 < h)
    (hgap : h ≤ w - v) {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    ∃ α : ℝ,
      Homogeneous (fun l => (A.limits.precisionAt l) ^ h) (fun l => (A.limits.meshAt l).p)
        (A.limits.blockTestParentAt i v w h (.inr (0, k)))
        (fun l => rawObservationCode (A.limits.blockTestChildAt i v w h (.inr (0, k)) l)) α ∧
      (A.limits.time (v + h * blockPrefixDepth N k) - A.limits.time v) / h ≤ α := by
  obtain ⟨a, Ha, Hmean⟩ := SelectedMixedMeshProfile.exists_time_block_test_profile A
    hm.le hv.1.le hvw hh hgap hN k
  have hvt : v ≤ v + h * blockPrefixDepth N k :=
    le_add_of_nonneg_right (mul_nonneg hh.le (blockPrefixDepth_bounds hN k).1)
  have hlow := A.path.time_parameter_lower_of_limit hγ hγ1 hβ hm Hbase Hbelow A.chart
    A.b A.b_lipschitz A.b_eq A.matched hv hvt (matchedApertureDepths m i v) Hmean
  exact ⟨a / h, Ha, div_le_div_of_nonneg_right hlow hh.le⟩

/-- A single aspect-zero rate gap gives a common positive normal-prefix
rate on every actual finite block. This also covers the zero-depth test. -/
theorem exists_normal_prefix_center_lower {δ : ℝ}
    (Hbetter : FiniteBound γ (β - δ) 0) {i v w h : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) (hvw : v ≤ w) (hw : w < 1) (hh : 0 < h)
    (hgapm : h ≤ m * (w - v)) {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) :
    ∃ α : ℝ,
      Homogeneous (fun l => (A.limits.precisionAt l) ^ h) (fun l => (A.limits.meshAt l).p)
        (A.limits.blockTestParentAt i v w h (.inr (1, k)))
        (fun l => rawObservationCode (A.limits.blockTestChildAt i v w h (.inr (1, k)) l)) α ∧
      δ / (2 * m) * blockPrefixDepth N k ≤ α := by
  obtain ⟨a, Ha, Hmean⟩ := SelectedMixedMeshProfile.exists_normal_block_test_profile A
    hm.le hv.1.le hvw hh hgapm hN k
  refine ⟨a / h, Ha, ?_⟩
  have hd := blockPrefixDepth_bounds hN k
  by_cases hdpos : 0 < blockPrefixDepth N k
  · let t := v + h * blockPrefixDepth N k / m
    have hmt : m * t = m * v + h * blockPrefixDepth N k := by
      dsimp only [t]
      field_simp [hm.ne'] <;> ring
    have hvt : v < t := by
      have hpos := mul_pos hh hdpos
      nlinarith only [hmt, hpos, hm]
    have htw : t ≤ w := by
      have hle : h * blockPrefixDepth N k ≤ m * (w - v) := by
        have hle' : h * blockPrefixDepth N k ≤ h := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hd.2 hh.le
        exact hle'.trans hgapm
      nlinarith only [hmt, hle, hm]
    have hlow := A.path.normal_parameter_lower_of_limit hγ hγ1 hβ hm Hbase Hbelow A.chart
      A.b A.b_lipschitz A.b_eq A.matched Hbetter hv hvt (htw.trans_lt hw)
      (matchedApertureDepths m i v) (by simpa only [hmt] using Hmean)
    have heq : δ * (t - v) / 2 = (δ / (2 * m) * blockPrefixDepth N k) * h := by
      dsimp only [t]
      field_simp [hm.ne'] <;> ring
    rw [heq] at hlow
    exact (le_div_iff₀ hh).mpr hlow
  · have hdzero : blockPrefixDepth N k = 0 := le_antisymm (le_of_not_gt hdpos) hd.1
    have ha : 0 ≤ a := ge_of_tendsto Hmean (Eventually.of_forall fun l =>
      div_nonneg (Obs.condEnt_nonneg (A.limits.meshAt l).nonneg _ _)
        (Real.log_pos ((one_lt_div (A.limits.precisionAt_pos l)).mpr
          (A.limits.precisionAt_lt_one l))).le)
    rw [hdzero, mul_zero]
    exact div_nonneg ha hh.le

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
