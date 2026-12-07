import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Inverse

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.transit_attracting_asymptotics

open normalized_fatou_coordinates_five

/-- The defining correction series tends uniformly to zero to the right. -/
lemma correction_small {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}
    (h : Good G e R1 R K) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, ∀ u : ℂ, u ∈ petal R → X ≤ u.re →
      ‖phi G e u - psi e u‖ < ε := by
  let l : Filter ℂ := comap Complex.re atTop
  have hre : Tendsto Complex.re l atTop := tendsto_comap
  have hP : ∀ᶠ u in l, u ∈ petal R := by
    filter_upwards [hre.eventually (eventually_gt_atTop R)] with u hu
    exact hu.trans_le (re_le_rho u)
  have hterm (n : ℕ) : Tendsto (fun u => dterm G e n u) l (𝓝 0) := by
    have hn : Tendsto (fun u => ‖(Fmap G)^[n] u‖) l atTop := by
      apply tendsto_atTop_mono' l ?_ hre
      filter_upwards [hP] with u hu
      have hi := h.iterate_re hu n
      have hn := Complex.re_le_norm ((Fmap G)^[n] u)
      have hnat : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
    apply squeeze_zero_norm'
    · filter_upwards [hP] with u hu
      have hd := h.delta _ (h.iterate_mem hu n)
      simpa only [dterm, Function.iterate_succ_apply', Fmap] using hd
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hn)
  have hsum := tendsto_tsum_of_dominated_convergence (summable_bound K) hterm
    (hP.mono (fun u hu n => h.dterm_le hu n))
  have ht : Tendsto (fun u => phi G e u - psi e u) l (𝓝 0) := by
    simpa only [phi, add_sub_cancel_left, tsum_zero] using hsum
  have hev : ∀ᶠ u in l, ‖phi G e u - psi e u‖ < ε := by
    simpa only [norm_zero] using ht.norm.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨S, hS, hSX⟩ := mem_comap.mp hev
  obtain ⟨X, hX⟩ := eventually_atTop.mp hS
  exact ⟨X, fun u _ hu => hSX (hX u.re hu)⟩

/-- A bounded coordinate height bounds the height in the infinity coordinate. -/
lemma height_bound {G : ℂ → ℂ} {e : ℂ} {R1 R K H : ℝ}
    (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R)
    (hH : |(phi G e u).im| ≤ H) :
    |u.im| ≤ H + |bcoef e| * Real.pi + Mbound K := by
  have hE := Complex.abs_im_le_norm (phi G e u - psi e u)
  have hM := h.norm_phi_sub_psi_le hu
  have ha : |(log u).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact (abs_le.mpr ⟨(Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩)
  have hstep : u.im = (phi G e u).im - (phi G e u - psi e u).im +
      bcoef e * (log u).im := by
    simp only [psi, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    ring
  rw [hstep]
  calc _ ≤ |(phi G e u).im| + |(phi G e u - psi e u).im| +
      |bcoef e * (log u).im| := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ H + Mbound K + |bcoef e| * Real.pi := by
      rw [abs_mul]
      gcongr
      exact hE.trans hM
    _ = H + |bcoef e| * Real.pi + Mbound K := by ring

/-- Bounded coordinate height turns large real coordinate into large real infinity coordinate. -/
lemma real_part_large {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}
    (h : Good G e R1 R K) (H Y : ℝ) :
    ∃ X : ℝ, ∀ u : ℂ, u ∈ petal R → X ≤ (phi G e u).re →
      |(phi G e u).im| ≤ H → Y < u.re := by
  let B := |H| + |bcoef e| * Real.pi + Mbound K
  let A := |Y| + 1
  have hB : 0 ≤ B := by
    dsimp [B]
    have := Mbound_nonneg h
    positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A + |bcoef e| * Real.log (A + 2 * B + 1) + Mbound K + 1, ?_⟩
  intro u hu hX hH
  have hib : |u.im| ≤ B := (height_bound h hu hH).trans (by dsimp [B]; linarith [le_abs_self H])
  by_contra! hY
  have hre : u.re ≤ A := by dsimp [A]; linarith [le_abs_self Y]
  have hneg : -B ≤ u.re := by
    have hp : R < u.re + |u.im| := hu
    have := h.eight_le
    linarith
  have hu1 : 1 ≤ ‖u‖ := by linarith [half_lt_norm_of_mem_petal hu, h.eight_le]
  have hun : ‖u‖ ≤ A + 2 * B + 1 := by
    have har : |u.re| ≤ A + B := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im u]
  have hlog := Real.log_le_log (by linarith : 0 < ‖u‖) hun
  have hlog0 := Real.log_nonneg hu1
  have hE := Complex.re_le_norm (phi G e u - psi e u)
  have hM := h.norm_phi_sub_psi_le hu
  have hform : (phi G e u).re = u.re - bcoef e * Real.log ‖u‖ +
      (phi G e u - psi e u).re := by
    simp only [psi, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, log_re]
    ring
  have hb : -(bcoef e * Real.log ‖u‖) ≤ |bcoef e| * Real.log (A + 2 * B + 1) := by
    calc _ ≤ |bcoef e| * Real.log ‖u‖ := by
          nlinarith [neg_le_abs (bcoef e)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
  linarith


/-- A fixed translation has vanishing effect on the logarithmic term to the right. -/
lemma log_shift_small (s β : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ v : ℂ, Y ≤ v.re → ‖β * (log (v + s) - log v)‖ < ε := by
  let D := ‖β‖ * (2 * ‖s‖ ^ 2 + ‖s‖)
  refine ⟨max (2 * ‖s‖ + 1) (D / ε + 1), fun v hv => ?_⟩
  have hv1 : 2 * ‖s‖ + 1 ≤ v.re := (le_max_left _ _).trans hv
  have hvD : D / ε + 1 ≤ v.re := (le_max_right _ _).trans hv
  have hnv : 0 < ‖v‖ := by linarith [Complex.re_le_norm v, norm_nonneg s]
  have hnorm : 1 ≤ ‖v‖ := by linarith [Complex.re_le_norm v, norm_nonneg s]
  have hball : ∀ w : ℂ, ‖w - v‖ ≤ ‖v + s - v‖ → w ∈ slitPlane := by
    intro w hw
    rw [add_sub_cancel_left] at hw
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hh := (abs_le.mp ((Complex.abs_re_le_norm (w - v)).trans hw)).1
    simp only [sub_re] at hh
    linarith [norm_nonneg s]
  have hlog := norm_log_sub_log_sub_le hball
    (by simp only [add_sub_cancel_left]; linarith [Complex.re_le_norm v])
  have hbound : ‖log (v + s) - log v‖ ≤ (2 * ‖s‖ ^ 2 + ‖s‖) / ‖v‖ := by
    have htri := norm_add_le (log (v + s) - log v - (v + s - v) / v) ((v + s - v) / v)
    rw [sub_add_cancel, add_sub_cancel_left, norm_div] at htri
    simp only [add_sub_cancel_left] at hlog
    have hden : ‖v‖ ≤ ‖v‖ ^ 2 := by nlinarith
    have hfirst : 2 * ‖s‖ ^ 2 / ‖v‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 / ‖v‖ :=
      div_le_div_of_nonneg_left (by positivity) hnv hden
    calc _ ≤ 2 * ‖s‖ ^ 2 / ‖v‖ ^ 2 + ‖s‖ / ‖v‖ := htri.trans (add_le_add hlog le_rfl)
      _ ≤ 2 * ‖s‖ ^ 2 / ‖v‖ + ‖s‖ / ‖v‖ := add_le_add hfirst le_rfl
      _ = _ := by ring
  have hsmall : D / ‖v‖ < ε := by
    apply (div_lt_iff₀ hnv).mpr
    have hh : D / ε < ‖v‖ := by linarith [Complex.re_le_norm v]
    have := (div_lt_iff₀ hε).mp hh
    linarith
  calc ‖β * (log (v + s) - log v)‖ = ‖β‖ * ‖log (v + s) - log v‖ := norm_mul _ _
    _ ≤ ‖β‖ * ((2 * ‖s‖ ^ 2 + ‖s‖) / ‖v‖) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = D / ‖v‖ := by dsimp [D]; ring
    _ < ε := hsmall

/-- In a bounded coordinate-height strip, the shifted explicit coordinate matches phi. -/
lemma shifted_asymptotics {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}
    (h : Good G e R1 R K) (s : ℂ) {ε : ℝ} (hε : 0 < ε) (H : ℝ) :
    ∃ X : ℝ, ∀ v : ℂ, v ∈ petal R → X ≤ (phi G e v).re →
      |(phi G e v).im| ≤ H →
      1 + |(v + s).im| < (v + s).re ∧
      ‖(v + s - (bcoef e : ℂ) * log (v + s)) - (phi G e v + s)‖ < ε := by
  obtain ⟨Y₁, hY₁⟩ := correction_small h (show 0 < ε / 2 by positivity)
  obtain ⟨Y₂, hY₂⟩ := log_shift_small s (bcoef e : ℂ) (show 0 < ε / 2 by positivity)
  let Y₃ := 1 + H + |bcoef e| * Real.pi + Mbound K + |s.im| - s.re
  obtain ⟨X, hX⟩ := real_part_large h H (max Y₁ (max Y₂ Y₃))
  refine ⟨X, fun v hv hvX hvH => ?_⟩
  have hvY := hX v hv hvX hvH
  have h1 : Y₁ ≤ v.re := ((le_max_left _ _).trans_lt hvY).le
  have h2 : Y₂ ≤ v.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hvY.le
  have h3 : Y₃ < v.re := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hvY
  refine ⟨?_, ?_⟩
  · have hi := height_bound h hv hvH
    have hab := abs_add_le v.im s.im
    simp only [add_im, add_re]
    dsimp [Y₃] at h3
    linarith
  · have he : (v + s - (bcoef e : ℂ) * log (v + s)) - (phi G e v + s) =
        -(phi G e v - psi e v) - (bcoef e : ℂ) * (log (v + s) - log v) := by
      dsimp [psi]
      ring
    rw [he]
    calc _ ≤ ‖-(phi G e v - psi e v)‖ + ‖(bcoef e : ℂ) * (log (v + s) - log v)‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := by rw [norm_neg]; exact add_lt_add (hY₁ v hv h1) (hY₂ v h2)
      _ = ε := by ring

end Submission.Obl.transit_attracting_asymptotics
