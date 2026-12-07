import Submission.Obl.k4_narrow_projected_row_parents.ListsOfCompared
import Submission.Obl.k4_narrow_projected_row_parents.SlopeError
import Submission.Obl.k4_critical_affine_derivative_preparation.CriticalScales

namespace Submission.Obl.k4_narrow_projected_row_parents

open MeasureTheory Filter
open Submission.Obl.k4_general_parent_projected_layers
open Submission.Obl.k4_general_parent_projected_layers.PreparedModel
open PreparedModel

variable {α : Type} [MeasurableSpace α]

/-- The numerical inputs to the parent-cell comparison menu. -/
structure ComparisonMeshBounds (p : Parameters) (a : PreparedModel α) (k : ℕ)
    (r ξ E q' χ g' m Hβ : ℝ) : Prop where
  xi_pos : 0 < ξ
  time_pos : 0 < q'
  major_pos : 0 < χ
  slope_pos : 0 < g'
  area_eq : m = q' * g'
  error_pos : 0 < E
  time_mesh : a.q k r * ξ ≤ q'
  intercept_mesh : a.q k r * ξ * (1 + p.K k) + 2 * ξ ≤ χ
  velocity_mesh : ξ ≤ χ
  parent_slope : narrow p k r ≤ g'
  slope_mesh : ξ ≤ g'
  parent_area : a.q k r * narrow p k r ≤ m
  area_mesh : a.q k r * ξ ≤ m
  normalized_error : (Hβ + p.K k * ξ) / narrow p k r ≤ E
  unit_mesh : a.q k r * ξ ≤ 1

/-- A larger major bin preserves the required menu bounds. -/
theorem ComparisonMeshBounds.mono_major {p : Parameters} {a : PreparedModel α} {k : ℕ}
    {r ξ E q' χ χ' g' m Hβ : ℝ} (h : ComparisonMeshBounds p a k r ξ E q' χ g' m Hβ)
    (hχ : χ ≤ χ') : ComparisonMeshBounds p a k r ξ E q' χ' g' m Hβ :=
  { h with major_pos := h.major_pos.trans_le hχ
           intercept_mesh := h.intercept_mesh.trans hχ
           velocity_mesh := h.velocity_mesh.trans hχ }

/-- Exponent gaps discharge every mesh condition in `lists_of_compared`.
Only a lower exponent bound on the comparison area is needed. -/
theorem eventually_comparison_mesh_bounds (p : Parameters) (hp : p.Valid)
    (a : PreparedModel α) {R s r B D e mesh chiExp : ℝ}
    (hs : 0 < s) (hsr : s < r) (he : 0 < e)
    (hDs : p.ell * s ≤ D) (hD : D < (p.kappa + p.ell) * r)
    (hmeshD : D < mesh) (hmeshChi : chiExp < mesh)
    (hgap : e + p.ell * r < B) (hmesh : e + p.ell * r < mesh)
    (hat : ∀ᶠ k in atTop, a.AtlasAt p R k r)
    (H β q' m : ℕ → ℝ) (hH : ∀ k, 1 ≤ H k) (hHsub : Model.Subpow p.N H)
    (hm : ∀ k, m k = q' k * p.N k ^ (-p.ell * s))
    (hmlower : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, p.N k ^ (-D - δ) ≤ m k)
    (hβ : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, β k ≤ p.N k ^ (-B + δ)) :
    ∀ᶠ k in atTop, ComparisonMeshBounds p a k r (p.N k ^ (-mesh)) (p.N k ^ (-e))
      (q' k) (p.N k ^ (-chiExp)) (p.N k ^ (-p.ell * s)) (m k) (2 * H k * β k) := by
  have hN1 : ∀ k, 1 ≤ p.N k := fun k => by linarith [hp.1 k]
  have hNt := hp.2.1
  have hK := hp.2.2.1.1
  have hKsub := hp.2.2.1.2
  have hℓ : 0 < p.ell := hp.2.2.2.2.2.2.2.1
  have hmeshpos : 0 < mesh := (mul_pos hℓ hs).trans_le hDs |>.trans hmeshD
  let δ₁ : ℝ := ((p.kappa + p.ell) * r - D) / 2
  let δ₂ : ℝ := (mesh - D) / 2
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith
  have harea := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN1 hNt hK hKsub 1
    (show -(p.kappa + p.ell) * r < -D - δ₁ by dsimp [δ₁]; nlinarith)
    (show (0 : ℝ) ≤ 1 by norm_num)
  have hmajor := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN1 hNt hK hKsub 1 (show -mesh < -chiExp by linarith) (show (0 : ℝ) ≤ 4 by norm_num)
  have hslope := eventually_normalized_slope_error p.N H p.K β hN1 hNt hH hHsub
    hK hKsub hgap hmesh hβ
  filter_upwards [hat, hmlower δ₁ hδ₁, hmlower δ₂ hδ₂, harea, hmajor, hslope]
    with k hatk hml₁ hml₂ hak hχk hsk
  simp only [pow_one, one_mul] at hak hχk
  have hN : 0 < p.N k := by linarith [hp.1 k]
  have hKpos : 0 < p.K k := by linarith [hK k]
  have hξ : 0 < p.N k ^ (-mesh) := Real.rpow_pos_of_pos hN _
  have hg : 0 < p.N k ^ (-p.ell * s) := Real.rpow_pos_of_pos hN _
  have hq : 0 ≤ a.q k r := (q_pos a k r).le
  have hq1 : a.q k r ≤ 1 := by
    simpa only [PreparedModel.q, zpow_neg, zpow_natCast] using
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : 1 ≤ (2 : ℝ) ^ a.T k r)
  have hmpos : 0 < m k := (Real.rpow_pos_of_pos hN _).trans_le hml₂
  have hq' : 0 < q' k := by rw [hm k] at hmpos; nlinarith
  have hg1 : p.N k ^ (-p.ell * s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hN1 k) (by nlinarith)
  have hmq : m k ≤ q' k := by rw [hm k]; nlinarith
  have hξm : p.N k ^ (-mesh) ≤ m k := by
    apply le_trans _ hml₂
    apply Real.rpow_le_rpow_of_exponent_le (hN1 k)
    dsimp [δ₂]
    linarith
  have hqξm : a.q k r * p.N k ^ (-mesh) ≤ m k :=
    (mul_le_mul_of_nonneg_right hq1 hξ.le).trans (by simpa only [one_mul] using hξm)
  have hqupper : a.q k r ≤ p.K k * p.N k ^ (-p.kappa * r) := by
    have ht := Submission.Obl.k4_critical_affine_derivative_preparation.time_length_comparison
      hN hKpos hatk.1 hatk.2.1
    have ht' : a.q k r / p.K k ≤ p.N k ^ (-p.kappa * r) := by
      simpa only [PreparedModel.q, zpow_neg, zpow_natCast] using ht.1
    exact ((div_le_iff₀ hKpos).mp ht').trans_eq (mul_comm _ _)
  have hgr := narrow_pos p hp k r
  refine ⟨hξ, hq', Real.rpow_pos_of_pos hN _, hg, hm k, Real.rpow_pos_of_pos hN _,
    hqξm.trans hmq, ?_, ?_, ?_, ?_, ?_, hqξm, ?_, ?_⟩
  · calc a.q k r * p.N k ^ (-mesh) * (1 + p.K k) + 2 * p.N k ^ (-mesh)
        ≤ 4 * p.K k * p.N k ^ (-mesh) := by
          have := mul_le_mul_of_nonneg_right hq1 hξ.le
          nlinarith [hK k]
      _ ≤ p.N k ^ (-chiExp) := hχk.le
  · exact Real.rpow_le_rpow_of_exponent_le (hN1 k) (by linarith)
  · unfold narrow
    exact Real.rpow_le_rpow_of_exponent_le (hN1 k) (by nlinarith)
  · exact Real.rpow_le_rpow_of_exponent_le (hN1 k) (by linarith)
  · calc a.q k r * narrow p k r ≤ (p.K k * p.N k ^ (-p.kappa * r)) * narrow p k r := by
          gcongr
      _ = p.K k * p.N k ^ (-(p.kappa + p.ell) * r) := by
          unfold narrow
          rw [mul_assoc, ← Real.rpow_add hN]
          congr 2
          ring
      _ ≤ m k := hak.le.trans hml₁
  · rw [div_le_iff₀ (narrow_pos p hp k r)]
    simpa only [narrow, neg_mul, mul_neg, mul_comm] using hsk
  · have hξ1 : p.N k ^ (-mesh) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hN1 k) (by linarith)
    exact (mul_le_mul_of_nonneg_right hq1 hξ.le).trans (by simpa only [one_mul] using hξ1)

end Submission.Obl.k4_narrow_projected_row_parents
