import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.Smoothing
import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.Clearance

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable def inwardScale (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)

theorem inwardScale_pos (l : ℕ) : 0 < inwardScale l := by
  unfold inwardScale
  positivity

noncomputable def inwardKernel {n : ℕ} (r : ℝ) (hr : 0 < r) (l : ℕ) :
    ContDiffBump (0 : Space n) :=
  { rIn := inwardScale l * r / 8
    rOut := inwardScale l * r / 4
    rIn_pos := by have := inwardScale_pos l; positivity
    rIn_lt_rOut := by nlinarith [mul_pos (inwardScale_pos l) hr] }

/-- The canonical inward approximants, exposed so the common gradient trace can use them. -/
noncomputable def inwardApproximation {n : ℕ} (r : ℝ) (hr : 0 < r)
    (f : Space n → ℝ) (l : ℕ) (z : Space n) : ℝ :=
  smooth (inwardKernel r hr l) f (z + inwardScale l • Pi.single (Fin.last n) 1)

/-- One sequence of global smooth inward approximations has the required local signs. -/
theorem exists_signed_inward_approximants {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (d : Fin (n + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) {K : NNReal}
    (f : Space n → ℝ) (hf : LipschitzWith K f)
    (hinc : ∀ (z : Space n) (j : Fin (n + 1)) (t : ℝ),
      z ∈ {z | z ∈ cone c E ∧ z (Fin.last n) ∈ Ioo (0 : ℝ) 1} → 0 ≤ t →
      z + t • Pi.single j 1 ∈ {z | z ∈ cone c E ∧ z (Fin.last n) ∈ Ioo (0 : ℝ) 1} →
      0 ≤ f (z + t • Pi.single j 1) - f z ∧
        f (z + t • Pi.single j 1) - f z ≤ d j * t)
    (hrect : ∀ (z : Space n) (j k : Fin (n + 1)) (t s : ℝ), j ≠ k →
      0 ≤ t → 0 ≤ s →
      z ∈ {z | z ∈ cone c E ∧ z (Fin.last n) ∈ Ioo (0 : ℝ) 1} →
      z + t • Pi.single j 1 ∈ {z | z ∈ cone c E ∧ z (Fin.last n) ∈ Ioo (0 : ℝ) 1} →
      z + s • Pi.single k 1 ∈ {z | z ∈ cone c E ∧ z (Fin.last n) ∈ Ioo (0 : ℝ) 1} →
      z + t • Pi.single j 1 + s • Pi.single k 1 ∈
        {z | z ∈ cone c E ∧ z (Fin.last n) ∈ Ioo (0 : ℝ) 1} →
      f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
        f (z + s • Pi.single k 1) + f z ≤ 0) :
    ∃ (r : ℝ) (hr : 0 < r) (g : ℕ → Space n → ℝ), r ≤ 1 ∧
      Metric.ball (Pi.single (Fin.last n) (1 : ℝ)) r ⊆ cone c E ∧
      g = inwardApproximation r hr f ∧ (∀ l, ContDiff ℝ ∞ (g l)) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ {q | q.2 ∈ Ioo (0 : ℝ) 1} →
        Tendsto (fun l => ∫ q in Q, |g l (plane c q) - f (plane c q)|) atTop (𝓝 0) ∧
        (∀ᶠ l in atTop, ∀ q ∈ Q,
          (∀ j, 0 ≤ fderiv ℝ (g l) (plane c q) (Pi.single j 1) ∧
            fderiv ℝ (g l) (plane c q) (Pi.single j 1) ≤ d j) ∧
          (∀ j k : Fin (n + 1), j ≠ k →
            fderiv ℝ (fun z => fderiv ℝ (g l) z (Pi.single j 1))
              (plane c q) (Pi.single k 1) ≤ 0))) := by
  obtain ⟨r, hr, hr1, hball, hclear⟩ := exists_inward_clearance c hc E hE
  let t : ℕ → ℝ := fun l => 1 / ((l : ℝ) + 1)
  have ht (l : ℕ) : 0 < t l := by dsimp [t]; positivity
  have ht1 (l : ℕ) : t l ≤ 1 := by
    dsimp [t]
    simpa only [div_one] using
      (one_div_le_one_div_of_le (a := (1 : ℝ)) (b := (l : ℝ) + 1)
        zero_lt_one (le_add_of_nonneg_left (Nat.cast_nonneg l)))
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ : ℕ → ContDiffBump (0 : Space n) := fun l =>
    { rIn := t l * r / 8
      rOut := t l * r / 4
      rIn_pos := by positivity
      rIn_lt_rOut := by nlinarith [mul_pos (ht l) hr] }
  let e : Space n := Pi.single (Fin.last n) 1
  let g : ℕ → Space n → ℝ := fun l z => smooth (φ l) f (z + t l • e)
  have hg (l : ℕ) : ContDiff ℝ ∞ (g l) :=
    (contDiff_smooth (φ l) hf.continuous).comp (contDiff_id.add contDiff_const)
  have hdist (l : ℕ) (z : Space n) :
      dist (g l z) (f z) ≤ (K : ℝ) * (t l * r / 4 + t l) := by
    calc
      _ ≤ dist (smooth (φ l) f (z + t l • e)) (f (z + t l • e)) +
          dist (f (z + t l • e)) (f z) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * (φ l).rOut + (K : ℝ) * dist (z + t l • e) z :=
        add_le_add (dist_smooth_le (φ l) hf _) (hf.dist_le_mul _ _)
      _ = (K : ℝ) * (t l * r / 4 + t l) := by
        simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (ht l), e, Pi.norm_single, norm_one, mul_one, φ]
        ring
  refine ⟨r, hr, g, hr1, hball, rfl, hg, ?_⟩
  intro Q hQ hQW
  constructor
  · have hbound (l : ℕ) (q : ℝ × ℝ) :
        ‖|g l (plane c q) - f (plane c q)|‖ ≤ (K : ℝ) * (r / 4 + 1) := by
      rw [Real.norm_eq_abs, abs_abs, ← Real.dist_eq]
      apply (hdist l _).trans
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      nlinarith [mul_le_mul_of_nonneg_right (ht1 l) hr.le]
    have hlim (q : ℝ × ℝ) :
        Tendsto (fun l => |g l (plane c q) - f (plane c q)|) atTop (𝓝 0) := by
      apply squeeze_zero (fun l => abs_nonneg _) (fun l => hdist l _)
      simpa using tendsto_const_nhds.mul ((ht0.mul_const r |>.div_const 4).add ht0)
    have hmeas (l : ℕ) : AEStronglyMeasurable
        (fun q => |g l (plane c q) - f (plane c q)|) (volume.restrict Q) :=
      (((hg l).continuous.comp (continuous_plane c)).sub
        (hf.continuous.comp (continuous_plane c))).abs.aestronglyMeasurable
    have hbi : Integrable (fun _ : ℝ × ℝ => (K : ℝ) * (r / 4 + 1))
        (volume.restrict Q) := by
      haveI : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ.measure_lt_top⟩
      exact integrable_const _
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ => (K : ℝ) * (r / 4 + 1))
        hmeas hbi (fun l => .of_forall (hbound l)) (.of_forall hlim)
  · by_cases hQne : Q.Nonempty
    · obtain ⟨q₀, hq₀, hmax⟩ := hQ.exists_isMaxOn hQne continuous_snd.continuousOn
      have hq₀1 : q₀.2 < 1 := (hQW hq₀).2
      have hsmall : ∀ᶠ l in atTop, q₀.2 + t l * (1 + r) < 1 := by
        have hlim : Tendsto (fun l => q₀.2 + t l * (1 + r)) atTop (𝓝 q₀.2) := by
          simpa using tendsto_const_nhds.add (ht0.mul_const (1 + r))
        exact hlim.eventually (gt_mem_nhds hq₀1)
      filter_upwards [hsmall] with l hl q hq
      have hmaxq : q.2 ≤ q₀.2 := hmax hq
      have hcl := hclear (t l) q (ht l) (hQW hq).1
        (by linarith only [hmaxq, hl])
      have hsign := smooth_coordinate_signs (φ l) hf.continuous hd hinc hrect
        (x := plane c q + t l • e) (Metric.ball_subset_ball (by
          change 2 * (t l * r / 4) ≤ t l * r
          nlinarith [mul_pos (ht l) hr]) |>.trans hcl)
      constructor
      · simpa only [g, fderiv_comp_add_right] using hsign.1
      · intro j k hjk
        have heq : fderiv ℝ (fun z => fderiv ℝ (g l) z (Pi.single j 1)) (plane c q) =
            fderiv ℝ (fun z => fderiv ℝ (smooth (φ l) f) z (Pi.single j 1))
              (plane c q + t l • e) := by
          simp only [g, fderiv_comp_add_right]
          exact fderiv_comp_add_right (f := fun z =>
            fderiv ℝ (smooth (φ l) f) z (Pi.single j 1)) (t l • e)
        rw [heq]
        exact hsign.2 j k hjk
    · filter_upwards with l q hq
      exact (hQne ⟨q, hq⟩).elim

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
