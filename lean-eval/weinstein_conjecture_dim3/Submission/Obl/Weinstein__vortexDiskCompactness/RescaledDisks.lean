import Submission.Obl.Weinstein__vortexDiskCompactness.Estimates
import Submission.Obl.Weinstein__vortexDiskCompactness.Rescale
namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Set Filter Metric Function Real Submission.Lib.MonopoleVortices
open scoped Topology ContDiff NNReal

theorem placed_dist_le (c w : ℂ) (L : ℂ →L[ℝ] ℂ) {s : ℝ} (hs : 0 < s) :
    dist (place c (s⁻¹ • L) w) c ≤ ‖L‖*‖w‖/s := by
  rw [place, smul_apply, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hs, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm w) (inv_nonneg.mpr hs.le)

theorem eventually_placed_dist {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop atTop)
    (c : ℕ → ℂ) (L : ℂ →L[ℝ] ℂ) (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) R, dist (place (c n) ((s n)⁻¹ • L) w) (c n) < ε := by
  filter_upwards [(ht.const_div_atTop (‖L‖*R)).eventually_lt_const he] with n hn w hw
  apply (placed_dist_le (c n) w L (hs n)).trans_lt
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mem_ball_zero_iff.mp hw).le (norm_nonneg L)) (hs n).le).trans_lt hn

theorem eventually_placed_mem {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop atTop)
    {c : ℕ → ℂ} {x : ℂ} (hc : Tendsto c atTop (𝓝 x)) (L : ℂ →L[ℝ] ℂ) (R : ℝ)
    {U : Set ℂ} (hU : U ∈ 𝓝 x) :
    ∀ᶠ n in atTop, MapsTo (place (c n) ((s n)⁻¹ • L)) (ball 0 R) U := by
  obtain ⟨b,hb,hinc⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [eventually_placed_dist hs ht c L R (half_pos hb), tendsto_nhds.mp hc _ (half_pos hb)]
    with n hn hn' w hw
  exact hinc ((dist_triangle _ (c n) x).trans_lt (by linarith [hn w hw]))

theorem scaled_pack_obstruction {r : ℕ → ℝ} {u : ℕ → ℂ → ℂ} {d : ℝ} {N n : ℕ}
    (hd : 0 < d) (hp : PackBound r u d N) {L : ℂ →L[ℝ] ℂ} {κ : ℝ≥0}
    (hκ : 0 < κ) (hL : AntilipschitzWith κ L) (c : ℂ) (R : ℝ) (hs : 0 < sqrt (r n)) :
    let P := place c ((sqrt (r n))⁻¹ • L)
    (∀ z ∈ ball (0 : ℂ) R, ‖P z‖ ≤ 3/8) →
    ∀ w : Fin (N+1) → ℂ, (∀ i, ‖w i‖ < R ∧ ‖(u n ∘ P) (w i)‖ ≤ 1/2) →
      Pairwise (fun i j ↦ (κ : ℝ)*(2*d) ≤ dist (w i) (w j)) → False := by
  classical
  intro P hsmall w hw hsep
  let W := P ∘ w
  have hreal : 0 < (κ : ℝ) := by exact_mod_cast hκ
  have hdist : Pairwise (fun i j ↦ 2*d / sqrt (r n) ≤ dist (W i) (W j)) := by
    intro i j hij
    have h := (hsep hij).trans (hL.le_mul_dist (w i) (w j))
    have h' := (mul_le_mul_iff_right₀ hreal).mp h
    change _ ≤ dist (c + (sqrt (r n))⁻¹ • L (w i)) (c + (sqrt (r n))⁻¹ • L (w j))
    rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hs, div_eq_inv_mul]
    gcongr
  have hinj : Injective W := by
    intro i j hij
    by_contra hne
    have h := hdist hne
    dsimp only at h
    rw [hij, dist_self] at h
    exact (not_le.mpr (by positivity)) h
  let S := Finset.univ.image W
  have hcard := hp n S (by
    intro p hp'
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp'
    exact ⟨hsmall _ (mem_ball_zero_iff.mpr (hw i).1), (hw i).2⟩) (by
    intro p hpi q hq hpq
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hpi
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hq
    exact hdist (fun h ↦ hpq (congrArg W h)))
  simp [S, Finset.card_image_of_injective _ hinj] at hcard

end Submission.Obl.Weinstein__vortexDiskCompactness
