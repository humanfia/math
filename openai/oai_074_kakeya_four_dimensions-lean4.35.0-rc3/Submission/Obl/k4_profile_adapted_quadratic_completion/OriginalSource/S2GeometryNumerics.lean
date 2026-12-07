import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NarrowClassScales
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.UnifiedPacketGraph
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassNumerics

/-! Scalar geometry budgets for the actual fixed-preclass S2 source. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory
set_option autoImplicit false
noncomputable section

theorem narrow_class_ceiling_envelope {N α H : ℝ}
    (hN : 0 < N) (hα : N^α ≤ H) : narrowClassCeiling N α ≤ 4 * H^2 := by
  have hp : 0 ≤ N^α := (Real.rpow_pos_of_pos hN _).le
  unfold narrowClassCeiling
  rw [show 2*α = α*(2 : ℝ) by ring,Real.rpow_mul hN.le,Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hα 2) (by norm_num)

theorem class_window_constant_envelope {N α κ H : ℝ}
    (hN : 0 < N) (hH : 1936 ≤ H) (hκ : 0 ≤ κ) (hκH : κ ≤ H) (hαH : N^α ≤ H) :
    2 * classWindowConstant N α (packetCoreNear κ)
      (packetCoreError κ N α (narrowClassCeiling N α)) ≤ H^12 := by
  have hH0 : 0 ≤ H := by linarith only [hH]
  have hH1 : 1 ≤ H := by linarith only [hH]
  have hα0 : 0 ≤ N^α := (Real.rpow_pos_of_pos hN _).le
  have hκ4 : κ^4 ≤ H^4 := pow_le_pow_left₀ hκ hκH 4
  have hceiling := narrow_class_ceiling_envelope hN hαH
  have hH25 : H^2 ≤ H^5 := pow_le_pow_right₀ hH1 (by norm_num)
  have herror : packetCoreError κ N α (narrowClassCeiling N α) ≤ 20 * H^5 := by
    unfold packetCoreError
    calc
      _ ≤ 16 * H * H^4 + 4 * H^2 := by gcongr
      _ ≤ 16 * H * H^4 + 4 * H^5 := by gcongr
      _ = _ := by ring
  have hH46 : H^4 ≤ H^6 := pow_le_pow_right₀ hH1 (by norm_num)
  have hH16 : H ≤ H^6 := by simpa only [pow_one] using pow_le_pow_right₀ hH1 (by norm_num : 1 ≤ 6)
  have herror0 : 0 ≤ packetCoreError κ N α (narrowClassCeiling N α) := by
    unfold packetCoreError narrowClassCeiling
    positivity
  calc
    _ ≤ 2 * (8 * H^4 + 8 * H * (20 * H^5 + 6)) := by
      unfold classWindowConstant packetCoreNear
      gcongr
    _ = 16 * H^4 + 320 * H^6 + 96 * H := by ring
    _ ≤ 432 * H^6 := by linarith only [hH46,hH16]
    _ ≤ H * H^6 := mul_le_mul_of_nonneg_right (by linarith only [hH]) (pow_nonneg hH0 6)
    _ = H^7 := by ring
    _ ≤ H^12 := pow_le_pow_right₀ hH1 (by norm_num)

theorem class_window_power_budget {N α κ lam : ℝ}
    (hN : 0 < N) (hH : 1936 ≤ N^lam) (hκ : 0 ≤ κ)
    (hκH : κ ≤ N^lam) (hαH : N^α ≤ N^lam) :
    2 * classWindowConstant N α (packetCoreNear κ)
      (packetCoreError κ N α (narrowClassCeiling N α)) ≤ N^(12*lam) := by
  have hh := class_window_constant_envelope hN hH hκ hκH hαH
  have heq : (N^lam)^12 = N^(12*lam) := by
    rw [← Real.rpow_mul_natCast hN.le]
    congr 1
    ring
  exact hh.trans_eq heq

theorem original_hidden_gap_from_envelope {N κ α lam ri rj gain : ℝ}
    (hN : 1 ≤ N) (hH : 32 ≤ N^lam) (hκ : 0 ≤ κ)
    (hκH : κ ≤ N^lam) (hαH : N^α ≤ N^lam)
    (hdepth : ri+gain ≤ rj) (hbudget : 7*lam ≤ gain) :
    16 * (N^α)^2 * κ^4 * delta N rj ≤ delta N ri := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hH0 : 0 ≤ N^lam := (Real.rpow_pos_of_pos hN0 _).le
  have hα0 : 0 ≤ N^α := (Real.rpow_pos_of_pos hN0 _).le
  have hcoeff : 32 * (N^α)^2 * κ^4 ≤ N^(7*lam) := by
    calc
      _ ≤ 32 * (N^lam)^2 * (N^lam)^4 := by gcongr
      _ = 32 * (N^lam)^6 := by ring
      _ ≤ N^lam * (N^lam)^6 := mul_le_mul_of_nonneg_right hH (pow_nonneg hH0 6)
      _ = (N^lam)^7 := by ring
      _ = _ := by rw [← Real.rpow_mul_natCast hN0.le]; congr 1; ring
  have hj : delta N rj ≤ 2 * N^(-rj) :=
    (Submission.Obl.k4_profile_density_bounds.width_bounds hN0 rj).2
  have hi : N^(-ri) ≤ delta N ri :=
    (Submission.Obl.k4_profile_density_bounds.width_bounds hN0 ri).1
  calc
    _ ≤ 16 * (N^α)^2 * κ^4 * (2 * N^(-rj)) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (32 * (N^α)^2 * κ^4) * N^(-rj) := by ring
    _ ≤ N^(7*lam) * N^(-rj) := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_pos_of_pos hN0 _).le
    _ = N^(7*lam-rj) := by simpa only [sub_eq_add_neg] using (Real.rpow_add hN0 (7*lam) (-rj)).symm
    _ ≤ N^(-ri) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hdepth,hbudget])
    _ ≤ _ := hi

theorem NarrowClassScales.hidden_gap {W m : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {N L ρ Ξ α e loss κ₁ lam : ℝ} {s : ℕ → ℝ}
    (sc : NarrowClassScales p a N L ρ Ξ α e loss κ₁ m s)
    (hN : 1 ≤ N) (hH : 1936 ≤ N^lam) (hκ : 0 ≤ p.κ)
    (hκH : p.κ ≤ N^lam) (hαH : N^α ≤ N^lam) (hbudget : 7*lam ≤ 4*Ξ*L) :
    16 * (N^α)^2 * p.κ^4 * delta N (p.r sc.level) ≤ delta N (p.r a.level) :=
  original_hidden_gap_from_envelope hN (by linarith only [hH]) hκ hκH hαH
    sc.original_depth_gap hbudget

theorem preclass_basic_S2_inputs {N lam ρ Ξ L : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (hH : 1936 ≤ N^lam) (hbase : 12*lam ≤ ρ*Ξ*L) (J : ℕ) :
    0 < ((N^lam)^100)⁻¹ ∧
    0 < preclassRefineMesh (N^lam) J ∧
    preclassRefineMesh (N^lam) J ≤ 1/4 ∧
    ((N^lam)^100)⁻¹ * preclassRefineMesh (N^lam) J ≤ 1 ∧
    0 < ((N^lam)^preclassMarkedPower J)⁻¹ ∧
    0 < (N^lam)^preclassMarkedPower J ∧
    0 ≤ 12*lam ∧ 12*lam ≤ ρ*Ξ*L ∧ 2 ≤ N^lam := by
  have hH0 : 0 < N^lam := Real.rpow_pos_of_pos hN _
  have hH1 : 1 ≤ N^lam := by linarith only [hH]
  obtain ⟨ht,ht1,_,_⟩ := preclass_mesh_bounds (by linarith only [hH] : 729 ≤ N^lam) J
  refine ⟨by positivity,ht,ht1,?_,by positivity,by positivity,by positivity,hbase,by linarith only [hH]⟩
  have hr : ((N^lam)^100)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hH1)
  exact (mul_le_of_le_one_left ht.le hr).trans (by linarith only [ht1])

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
