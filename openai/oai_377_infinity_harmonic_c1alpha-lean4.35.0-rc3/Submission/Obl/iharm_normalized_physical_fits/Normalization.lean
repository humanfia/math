import Submission.Lib.IHarmRescaling
import Submission.Obl.iharm_normalized_physical_fits.NearbyComparison
import Submission.Obl.iharm_normalized_physical_fits.PhysicalBounds
import Submission.Obl.iharm_normalized_physical_fits.Coefficients
import Submission.Obl.iharm_cylinder_comparison

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

open Filter
open scoped Topology

set_option maxHeartbeats 1000000

/-- Normalization and uniformly bounded coefficients of nearby physical fits. -/
theorem normalized_physical_fits :
∀ (m : ℕ), ∀ (e : (EuclideanSpace ℝ (Fin (m + 1)))) (L : ℝ) (U : ℕ → (EuclideanSpace ℝ (Fin (m + 1))) → ℝ) (z : ℕ → (EuclideanSpace ℝ (Fin (m + 1)))) (r l : ℕ → ℝ), 1 ≤ m → ‖e‖ = 1 → (∀ i : ℕ, ContinuousOn (U i) (Metric.ball 0 1)) → (∀ (i : ℕ) (Z : (EuclideanSpace ℝ (Fin (m + 1)))) (s : ℝ), U i (Z + s • e) = U i Z + s) → (∀ i : ℕ, ∀ Z ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin (m + 1)))) (7 / 8), ∀ W ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin (m + 1)))) (7 / 8), |U i Z - U i W| ≤ L * ‖Z - W‖) → (∀ i : ℕ, ‖z i‖ < 3 / 4) → (∀ i : ℕ, 0 < r i) → (∀ i : ℕ, 0 < l i) → Filter.Tendsto (fun i => r i / (3 / 4 - ‖z i‖)) Filter.atTop (nhds 0) → Filter.Tendsto l Filter.atTop (nhds 0) → (∀ M : ℝ, 2 ≤ M → ∀ᶠ i in Filter.atTop, ∀ (w : (EuclideanSpace ℝ (Fin (m + 1)))) (ρ : ℝ), ‖w - z i‖ ≤ M * r i → 0 < ρ → ρ ≤ M * r i → ∃ (N : (EuclideanSpace ℝ (Fin (m + 1)))) (d : ℝ), ‖N‖ = 1 ∧ 0 < d ∧ ∀ Z : (EuclideanSpace ℝ (Fin (m + 1))), |inner ℝ N (Z - w)| ≤ ρ → ‖Z - w - inner ℝ N (Z - w) • N‖ ≤ Real.sqrt (32 * l i) * ρ → |U i Z - U i w - d * inner ℝ N (Z - w)| ≤ (32 * l i) * ρ) → ∃ (Q : (ℕ → ((EuclideanSpace ℝ (Fin m)) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin (m + 1))))) (c : ℕ → ℝ) (v : ℕ → (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ), (∀ i : ℕ, 0 < c i) ∧ (∀ᶠ i in Filter.atTop, 1 / 2 ≤ c i ∧ c i ≤ L + 1) ∧ (∀ (i : ℕ) (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), ‖Q i (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2) ∧ (∀ (i : ℕ) (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), U i (z i + r i • Q i (Real.sqrt (l i) • x, t)) = U i (z i) + r i * c i * (t + l i * v i (x, t))) ∧ (∀ i : ℕ, v i (0, 0) = 0) ∧ (∀ K : ℝ, 0 < K → ∀ᶠ i in Filter.atTop, ContinuousOn (v i) (Metric.closedBall (0 : (EuclideanSpace ℝ (Fin m)) × ℝ) K)) ∧ (∀ (K S : ℝ), 1 ≤ K → 0 < S → ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in Filter.atTop, ∀ (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → ∃ (N : (EuclideanSpace ℝ (Fin (m + 1)))) (d : ℝ) (p : (EuclideanSpace ℝ (Fin m))) (q : ℝ), ‖N‖ = 1 ∧ 0 < d ∧ d • N = c i • Q i (Real.sqrt (l i) • p, 1 + l i * q) ∧ ‖p‖ + |q| ≤ B ∧ ∀ Z : (EuclideanSpace ℝ (Fin (m + 1))), |inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)))| ≤ S * r i → ‖Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)) - inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t))) • N‖ ≤ Real.sqrt (32 * l i) * (S * r i) → |U i Z - U i (z i + r i • Q i (Real.sqrt (l i) • x, t)) - d * inner ℝ N (Z - (z i + r i • Q i (Real.sqrt (l i) • x, t)))| ≤ (32 * l i) * (S * r i)) := by
  classical
  intro m e L U z r l hm he hcont hinc hlip hz hr hl hrel hllim hgood
  have hrlim := tendsto_radii_zero hz hr hrel
  have hbounded : ∀ M : ℝ, 2 ≤ M → ∀ᶠ i in atTop,
      ∀ (w : EuclideanSpace ℝ (Fin (m + 1))) (H : ℝ),
        ‖w - z i‖ ≤ M * r i → 0 < H → H ≤ M * r i →
          BoundedGood (U i) w H (32 * l i) (1 / 2) (L + 1) := by
    intro M hM
    filter_upwards [hgood M hM,
      eventually_physical_slope_bounds he hz hr hl hrlim hllim hinc hlip M (by linarith)]
      with i hg hb
    intro w H hw hH hHM
    obtain ⟨N, c, hN, hc, hf⟩ := hg w H hw hH hHM
    obtain ⟨hca, hcb⟩ := hb w N H c hw hH hHM hN hc.le hf
    exact ⟨N, c, hN, hca, hcb, hf⟩
  let good (i : ℕ) := BoundedGood (U i) (z i) (r i) (32 * l i) (1 / 2) (L + 1)
  have hgoodbase : ∀ᶠ i in atTop, good i := by
    filter_upwards [hbounded 2 (by norm_num)] with i hi
    have hri := hr i
    exact hi (z i) (r i) (by simp; positivity) (hr i) (by linarith [hr i])
  have hchoose : ∀ i : ℕ, ∃ (N : EuclideanSpace ℝ (Fin (m + 1))) (c : ℝ),
      ‖N‖ = 1 ∧ 0 < c ∧ (good i → 1 / 2 ≤ c ∧ c ≤ L + 1 ∧
        CylFit (U i) (z i) (r i) (32 * l i) N c) := by
    intro i
    by_cases hi : good i
    · obtain ⟨N, c, hN, hca, hcb, hf⟩ := hi
      exact ⟨N, c, hN, by linarith, fun _ => ⟨hca, hcb, hf⟩⟩
    · exact ⟨e, 1, he, zero_lt_one, fun h => (hi h).elim⟩
  choose N c hN hc hchosen using hchoose
  let O : ℕ → OrthoFrame m := fun i => fittedFrame (N i)
  let v := fun i => rescale (U i) (z i) (r i) (c i) (l i) (O i)
  have haxis : ∀ i, (O i).map (0, 1) = N i := fun i => fittedFrame_axis (N i) (hN i)
  have hbase : ∀ᶠ i in atTop, 1 / 2 ≤ c i ∧ c i ≤ L + 1 ∧
      CylFit (U i) (z i) (r i) (32 * l i) ((O i).map (0, 1)) (c i) := by
    filter_upwards [hgoodbase] with i hi
    simpa only [haxis i] using hchosen i hi
  have hsmall : ∀ᶠ i in atTop, l i ≤ 1 / 64 :=
    hllim.eventually (ge_mem_nhds (by norm_num))
  refine ⟨fun i => (O i).map, c, v, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hbase.mono fun i hi => ⟨hi.1, hi.2.1⟩
  · intro i x t
    exact (O i).norm_sq (x, t)
  · intro i x t
    dsimp [v, rescale]
    field_simp [(hr i).ne', (hc i).ne', (hl i).ne']
    <;> ring
  · intro i
    exact rescale_zero _ _ _ _ _ _
  · intro K hK
    filter_upwards [eventually_nearby_ball_subset hz hrlim (2 * K), hsmall] with i hi hli
    have hri := hr i
    have hs : Real.sqrt (l i) ≤ 1 := (Real.sqrt_le_one).2 (by linarith)
    have himage : (fun X : EuclideanSpace ℝ (Fin m) × ℝ =>
        z i + r i • (O i).map (Real.sqrt (l i) • X.1, X.2)) '' Metric.closedBall 0 K ⊆
        Metric.ball 0 1 := by
      rintro y ⟨X, hX, rfl⟩
      have hX' : ‖X‖ ≤ K := by simpa only [Metric.mem_closedBall, dist_zero_right] using hX
      have hx : ‖X.1‖ ≤ K := (norm_fst_le X).trans hX'
      have ht : |X.2| ≤ K := by simpa only [Real.norm_eq_abs] using (norm_snd_le X).trans hX'
      have hn := (O i).norm_le (Real.sqrt (l i) • X.1, X.2)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
      have hp : Real.sqrt (l i) * ‖X.1‖ ≤ K :=
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by simpa using hx)
      have h2 : ‖(O i).map (Real.sqrt (l i) • X.1, X.2)‖ ≤ 2 * K := by linarith
      have hh : ‖r i • (O i).map (Real.sqrt (l i) • X.1, X.2)‖ ≤ 2 * K * r i := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
        nlinarith only [mul_le_mul_of_nonneg_left h2 (hr i).le]
      have hball := (hi (z i) _ (by simp; positivity) hh).2
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      linarith
    have hmap : Continuous (fun X : EuclideanSpace ℝ (Fin m) × ℝ =>
        z i + r i • (O i).map (Real.sqrt (l i) • X.1, X.2)) := by fun_prop
    have hu := (hcont i).comp hmap.continuousOn (Set.mapsTo_iff_image_subset.mpr himage)
    exact ((hu.sub continuousOn_const).sub
      (continuousOn_const.mul continuous_snd.continuousOn)).div_const _
  · intro K S hK hS
    let b : ℝ := max (L + 1) 1
    have hb : 0 ≤ b := le_trans (by norm_num) (le_max_right _ _)
    obtain ⟨C₀, hcmp₀⟩ := Submission.iharm_cylinder_comparison (m + 1) (1 / 2) b (by norm_num)
    let C : ℝ := max C₀ 1
    have hC : 0 ≤ C := le_trans (by norm_num) (le_max_right _ _)
    have hcmp : CylComparison (E := EuclideanSpace ℝ (Fin (m + 1))) (1 / 2) b C :=
      cylComparison_mono (show CylComparison (1 / 2) b C₀ from hcmp₀) (le_max_left _ _)
    obtain ⟨M, D, hM, hD, hnear⟩ := nearby_cylinder_comparison (a := (1 / 2 : ℝ))
      (b := b) hC (by linarith : 0 ≤ K) hS
    let M' : ℝ := max M (max (2 * K) S)
    have hMM' : M ≤ M' := le_max_left _ _
    have hKM' : 2 * K ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
    have hSM' : S ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
    let A : ℝ := D * Real.sqrt 32
    let B : ℝ := 32 * D
    let B₀ : ℝ := 1 + 2 * b * A + 2 * B + b * A ^ 2
    have hA : 0 ≤ A := mul_nonneg hD (Real.sqrt_nonneg _)
    have hB : 0 ≤ B := mul_nonneg (by norm_num) hD
    have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
    refine ⟨B₀, hB₀, ?_⟩
    filter_upwards [hbase, hbounded M' (hM.trans hMM'), hsmall] with i hi hgi hli
    intro x t hx ht
    have hs : Real.sqrt (l i) ≤ 1 := (Real.sqrt_le_one).2 (by linarith)
    have hgib : ∀ w H, ‖w - z i‖ ≤ M' * r i → 0 < H → H ≤ M' * r i →
        BoundedGood (U i) w H (32 * l i) (1 / 2) b := by
      intro w H hw hH hHM
      obtain ⟨N, d, hN, hda, hdb, hf⟩ := hgi w H hw hH hHM
      exact ⟨N, d, hN, hda, hdb.trans (le_max_left _ _), hf⟩
    have hn := (O i).norm_le (Real.sqrt (l i) • x, t)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    have hp : Real.sqrt (l i) * ‖x‖ ≤ K :=
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by simpa using hx)
    have hn2 : ‖(O i).map (Real.sqrt (l i) • x, t)‖ ≤ 2 * K := by linarith
    have hw : ‖z i + r i • (O i).map (Real.sqrt (l i) • x, t) - z i‖ ≤ M' * r i := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
      calc
        r i * ‖(O i).map (Real.sqrt (l i) • x, t)‖ ≤ r i * (2 * K) :=
          mul_le_mul_of_nonneg_left hn2 (hr i).le
        _ ≤ M' * r i := by nlinarith only [mul_le_mul_of_nonneg_right hKM' (hr i).le]
    obtain ⟨N', d, hN', hda, hdb, hf⟩ := hgib _ (S * r i) hw
      (mul_pos hS (hr i)) (mul_le_mul_of_nonneg_right hSM' (hr i).le)
    have hμθ : Real.sqrt (l i) ≤ Real.sqrt (32 * l i) := by
      apply Real.sqrt_le_sqrt
      linarith [hl i]
    have hcomp := hnear (U i) (z i) (O i) (c i) (32 * l i) (r i) (Real.sqrt (l i))
      hcmp (mul_pos (by norm_num) (hl i)) (by linarith) (hr i)
      (Real.sqrt_nonneg _) hs hμθ hi.1 (hi.2.1.trans (le_max_left _ _)) hi.2.2
      (fun w H hw hH hHM => hgib w H
        (hw.trans (mul_le_mul_of_nonneg_right hMM' (hr i).le)) hH
        (hHM.trans (mul_le_mul_of_nonneg_right hMM' (hr i).le))) x t N' d hx ht hN' hda hdb hf
    have hdir : ‖N' - (O i).map (0, 1)‖ ≤ A * Real.sqrt (l i) := by
      simpa [A, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32), norm_sub_rev, mul_assoc] using hcomp.1
    have hlen : |d - c i| ≤ B * l i := by simpa [B, abs_sub_comm, mul_assoc, mul_left_comm] using hcomp.2
    have hbound := normalized_coefficients_bound (O i) hN' (by linarith) hi.1 hdb
      (hl i) hA hB hdir hlen
    refine ⟨N', d, normalizedP (O i) (c i) (l i) (d • N'),
      normalizedQ (O i) (c i) (l i) (d • N'), hN', by linarith, ?_, ?_, hf⟩
    · calc
        d • N' = (O i).map
            ((c i * Real.sqrt (l i)) • normalizedP (O i) (c i) (l i) (d • N'),
              c i * (1 + l i * normalizedQ (O i) (c i) (l i) (d • N'))) :=
          (normalized_reconstruct (O i) (hc i).ne' (hl i) (d • N')).symm
        _ = c i • (O i).map
            (Real.sqrt (l i) • normalizedP (O i) (c i) (l i) (d • N'),
              1 + l i * normalizedQ (O i) (c i) (l i) (d • N')) := by
          simpa only [Prod.smul_mk, smul_smul, smul_eq_mul] using
            (O i).map.map_smul (c i)
              (Real.sqrt (l i) • normalizedP (O i) (c i) (l i) (d • N'),
                1 + l i * normalizedQ (O i) (c i) (l i) (d • N'))
    · dsimp [B₀]
      linarith only [hbound.1, hbound.2]

end Submission.Obl.iharm_normalized_physical_fits
