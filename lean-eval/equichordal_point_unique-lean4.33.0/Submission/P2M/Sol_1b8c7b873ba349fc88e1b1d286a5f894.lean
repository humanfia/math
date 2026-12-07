import Submission.P2M.Context_5c958f153bc8486c9f3870ba841c7708
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic
                                                   
                                      
                                                                
                     

open Topology Filter Metric Set
set_option autoImplicit false

theorem _root_.P2M_Sol_1b8c7b873ba349fc88e1b1d286a5f894.solution
    {g : ℂ → ℂ} {μ : ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hder : deriv g 0 = μ) (hμ0 : μ ≠ 0) (hμ : ‖μ‖ < 1) :
    ∃ r > 0, ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (Metric.ball 0 r) ∧
      ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧
      Set.MapsTo g (Metric.ball 0 r) (Metric.ball 0 r) ∧
      Set.EqOn (ψ ∘ g) (fun z => μ * ψ z) (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball 0 r,
        Tendsto (fun n : ℕ => μ⁻¹ ^ n * (g^[n]) z) atTop (nhds (ψ z))) ∧
      (μ.im = 0 →
        (∀ᶠ t : ℝ in nhds 0, (g (t : ℂ)).im = 0) →
          ∀ᶠ t : ℝ in nhds 0, (ψ (t : ℂ)).im = 0) := by
  have ha0 : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
  have ha2 : ‖μ‖ ^ 2 < ‖μ‖ := by nlinarith
  have hasqrt : ‖μ‖ < Real.sqrt ‖μ‖ :=
    (Real.lt_sqrt (norm_nonneg μ)).2 ha2
  obtain ⟨q, haq, hqsqrt⟩ := exists_between hasqrt
  have hq0 : 0 < q := ha0.trans haq
  have hsqrt1 : Real.sqrt ‖μ‖ < 1 := by
    rw [Real.sqrt_lt (norm_nonneg μ) zero_le_one]
    simpa using hμ
  have hq1 : q < 1 := hqsqrt.trans hsqrt1
  have hq2 : q ^ 2 < ‖μ‖ :=
    (Real.lt_sqrt hq0.le).1 hqsqrt
  obtain ⟨F, hF, hEq⟩ : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ z, g z = μ * z + z ^ 2 * F z := by
    obtain ⟨F, hF, hEq⟩ := hg.exists_eq_sum_add_pow_mul 2
    refine ⟨F, hF, ?_⟩
    intro z
    have hsum :
        (∑ i ∈ Finset.range 2,
          (z ^ i / (i.factorial : ℕ)) • iteratedDeriv i g 0) = μ * z := by
      norm_num [Finset.sum_range_succ, hg0, hder, iteratedDeriv_zero,
        iteratedDeriv_one, smul_eq_mul, mul_comm]
    have hz := hEq z
    rw [hsum] at hz
    simpa [smul_eq_mul, mul_comm] using hz
  obtain ⟨rG, hrG, hgG⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨rF, hrF, hFF⟩ := hF.exists_ball_analyticOnNhd
  have hboundNhd : ∀ᶠ z in nhds 0, ‖F z‖ < ‖F 0‖ + 1 := by
    have hevent : ∀ᶠ z in nhds 0, F z ∈ Metric.ball (F 0) 1 :=
      hF.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [hevent] with z hz
    have hz' : ‖F z - F 0‖ < 1 := by simpa [dist_eq_norm] using hz
    calc
      ‖F z‖ ≤ ‖F 0‖ + ‖F z - F 0‖ := by
        simpa [add_comm] using norm_le_norm_add_norm_sub' (F z) (F 0)
      _ < ‖F 0‖ + 1 := by
        simpa [add_comm] using add_lt_add_left hz' ‖F 0‖
  obtain ⟨rB, hrB, hFB⟩ := Metric.mem_nhds_iff.mp hboundNhd
  let M : ℝ := ‖F 0‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let r : ℝ := min rG (min rF (min rB ((q - ‖μ‖) / M)))
  have hqa : 0 < q - ‖μ‖ := sub_pos.mpr haq
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min hrG (lt_min hrF (lt_min hrB (div_pos hqa hM)))
  have hrG' : r ≤ rG := by dsimp [r]; exact min_le_left _ _
  have hrF' : r ≤ rF := by
    dsimp [r]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hrB' : r ≤ rB := by
    dsimp [r]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrC' : r ≤ (q - ‖μ‖) / M := by
    dsimp [r]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgBall : AnalyticOnNhd ℂ g (Metric.ball 0 r) :=
    hgG.mono (Metric.ball_subset_ball hrG')
  have hFBall : AnalyticOnNhd ℂ F (Metric.ball 0 r) :=
    hFF.mono (Metric.ball_subset_ball hrF')
  have hFbound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖F z‖ ≤ M := by
    intro z hz
    exact (hFB (Metric.ball_subset_ball hrB' hz)).le
  have hcontract : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖g z‖ ≤ q * ‖z‖ := by
    intro z hz
    have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hnM : ‖z‖ * M ≤ q - ‖μ‖ := by
      calc
        ‖z‖ * M ≤ r * M := mul_le_mul_of_nonneg_right hzr.le hM.le
        _ ≤ ((q - ‖μ‖) / M) * M :=
          mul_le_mul_of_nonneg_right hrC' hM.le
        _ = q - ‖μ‖ := by field_simp
    calc
      ‖g z‖ = ‖μ * z + z ^ 2 * F z‖ := by rw [hEq]
      _ ≤ ‖μ * z‖ + ‖z ^ 2 * F z‖ := norm_add_le _ _
      _ = ‖μ‖ * ‖z‖ + ‖z‖ ^ 2 * ‖F z‖ := by simp [norm_pow]
      _ ≤ ‖μ‖ * ‖z‖ + ‖z‖ ^ 2 * M := by
        gcongr
        exact hFbound z hz
      _ ≤ q * ‖z‖ := by nlinarith [norm_nonneg z]
  have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) r) (Metric.ball 0 r) := by
    intro z hz
    have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hqn : q * ‖z‖ ≤ ‖z‖ := by
      simpa using mul_le_mul_of_nonneg_right hq1.le (norm_nonneg z)
    have : ‖g z‖ < r := (hcontract z hz).trans_lt (hqn.trans_lt hzr)
    simpa [Metric.mem_ball, dist_zero_right] using this
  have hiter : ∀ n z, z ∈ Metric.ball (0 : ℂ) r →
      (g^[n]) z ∈ Metric.ball 0 r ∧ ‖(g^[n]) z‖ ≤ q ^ n * ‖z‖ := by
    intro n
    induction n with
    | zero =>
        intro z hz
        simpa using And.intro hz (le_refl ‖z‖)
    | succ n ih =>
        intro z hz
        have ihn := ih z hz
        constructor
        · simpa [Function.iterate_succ_apply'] using hmaps ihn.1
        · rw [Function.iterate_succ_apply']
          calc
            ‖g ((g^[n]) z)‖ ≤ q * ‖(g^[n]) z‖ := hcontract _ ihn.1
            _ ≤ q * (q ^ n * ‖z‖) :=
              mul_le_mul_of_nonneg_left ihn.2 hq0.le
            _ = q ^ (n + 1) * ‖z‖ := by ring
  have hiterDiff : ∀ n, DifferentiableOn ℂ (g^[n]) (Metric.ball (0 : ℂ) r) := by
    intro n
    exact hgBall.differentiableOn.iterate hmaps n
  let ψseq : ℕ → ℂ → ℂ := fun n z => μ⁻¹ ^ n * (g^[n]) z
  let inc : ℕ → ℂ → ℂ := fun n z => ψseq (n + 1) z - ψseq n z
  have hinc_eq : ∀ n z,
      inc n z = μ⁻¹ ^ (n + 1) * ((g^[n]) z) ^ 2 * F ((g^[n]) z) := by
    intro n z
    dsimp [inc, ψseq]
    have hcomm : (g^[n]) (g z) = g ((g^[n]) z) := by
      exact ((Function.Commute.self_iterate g n).eq z).symm
    rw [hcomm, hEq]
    have hcancel : μ⁻¹ ^ (n + 1) * μ = μ⁻¹ ^ n := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hμ0, mul_one]
    rw [mul_add, ← mul_assoc, hcancel]
    ring
  let ρ : ℝ := q ^ 2 / ‖μ‖
  have hρ0 : 0 < ρ := div_pos (sq_pos_of_pos hq0) ha0
  have hρ1 : ρ < 1 := (div_lt_one ha0).2 hq2
  let C : ℝ := r ^ 2 * M / ‖μ‖
  have hC0 : 0 < C := div_pos (mul_pos (sq_pos_of_pos hr) hM) ha0
  have hinc_bound : ∀ n z, z ∈ Metric.ball (0 : ℂ) r →
      ‖inc n z‖ ≤ C * ρ ^ n := by
    intro n z hz
    have hi := hiter n z hz
    have hzr : ‖z‖ ≤ r := by
      exact (show ‖z‖ < r by simpa [Metric.mem_ball, dist_zero_right] using hz).le
    have hi' : ‖(g^[n]) z‖ ≤ q ^ n * r :=
      hi.2.trans (mul_le_mul_of_nonneg_left hzr (pow_nonneg hq0.le n))
    calc
      ‖inc n z‖ = ‖μ‖⁻¹ ^ (n + 1) * ‖(g^[n]) z‖ ^ 2 * ‖F ((g^[n]) z)‖ := by
        rw [hinc_eq]
        simp [norm_pow]
      _ ≤ ‖μ‖⁻¹ ^ (n + 1) * (q ^ n * r) ^ 2 * M := by
        gcongr
        exact hFbound _ hi.1
      _ = C * ρ ^ n := by
        dsimp [C, ρ]
        rw [pow_succ, mul_pow, div_pow, inv_pow]
        rw [← pow_mul q n 2, ← pow_mul q 2 n]
        rw [Nat.mul_comm n 2]
        field_simp
  have hmajorant : Summable (fun n : ℕ => C * ρ ^ n) := by
    apply Summable.mul_left C
    apply summable_geometric_of_norm_lt_one
    simpa [Real.norm_eq_abs, abs_of_pos hρ0] using hρ1
  have hψseqDiff : ∀ n, DifferentiableOn ℂ (ψseq n) (Metric.ball (0 : ℂ) r) := by
    intro n
    dsimp [ψseq]
    exact (hiterDiff n).const_mul _
  have hincDiff : ∀ n, DifferentiableOn ℂ (inc n) (Metric.ball (0 : ℂ) r) := by
    intro n
    dsimp [inc]
    exact (hψseqDiff (n + 1)).sub (hψseqDiff n)
  let ψ : ℂ → ℂ := fun z => z + ∑' n : ℕ, inc n z
  have hsumDiff : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, inc n z)
      (Metric.ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm hmajorant hincDiff
      Metric.isOpen_ball hinc_bound
  have hψAnalytic : AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) r) := by
    apply DifferentiableOn.analyticOnNhd
    · exact differentiableOn_id.add hsumDiff
    · exact Metric.isOpen_ball
  have hinc0 : ∀ n, inc n 0 = 0 := by
    intro n
    have hfix : (g^[n]) 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih, hg0]
    rw [hinc_eq]
    simp [hfix]
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]
    simp [hinc0]
  have hgd : HasDerivAt g μ 0 := by
    simpa [hder] using hg.hasStrictDerivAt.hasDerivAt
  have hiterDeriv : ∀ n, HasDerivAt (g^[n]) (μ ^ n) 0 := by
    intro n
    exact HasDerivAt.iterate (x := (0 : ℂ)) hgd hg0 n
  have hψseqDeriv : ∀ n, HasDerivAt (ψseq n) 1 0 := by
    intro n
    have h := (hiterDeriv n).const_mul (μ⁻¹ ^ n)
    dsimp [ψseq]
    apply h.congr_deriv
    rw [← mul_pow, inv_mul_cancel₀ hμ0, one_pow]
  have hincDeriv : ∀ n, deriv (inc n) 0 = 0 := by
    intro n
    dsimp [inc]
    rw [deriv_fun_sub (hψseqDeriv (n + 1)).differentiableAt
      (hψseqDeriv n).differentiableAt]
    simp [(hψseqDeriv (n + 1)).deriv, (hψseqDeriv n).deriv]
  have hsumDeriv : deriv (fun z : ℂ => ∑' n : ℕ, inc n z) 0 = 0 := by
    have h0ball : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
    have hs := Complex.hasSum_deriv_of_summable_norm hmajorant hincDiff
      Metric.isOpen_ball hinc_bound h0ball
    have hzero : HasSum (fun n : ℕ => deriv (inc n) 0) 0 := by
      rw [show (fun n : ℕ => deriv (inc n) 0) = (fun _ : ℕ => (0 : ℂ)) from
        funext hincDeriv]
      exact hasSum_zero
    exact hs.unique hzero
  have hψDeriv : deriv ψ 0 = 1 := by
    dsimp [ψ]
    calc
      deriv (fun z : ℂ => z + ∑' n : ℕ, inc n z) 0 =
          deriv (fun z : ℂ => z) 0 +
            deriv (fun z : ℂ => ∑' n : ℕ, inc n z) 0 :=
        deriv_fun_add (f := fun z : ℂ => z)
          (g := fun z : ℂ => ∑' n : ℕ, inc n z)
          differentiableAt_id (hsumDiff.differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
      _ = 1 := by simp [hsumDeriv]
  have hincSummable : ∀ z, z ∈ Metric.ball (0 : ℂ) r →
      Summable (fun n : ℕ => inc n z) := by
    intro z hz
    exact hmajorant.of_norm_bounded (fun n => hinc_bound n z hz)
  have htelescopes : ∀ n z,
      (∑ k ∈ Finset.range n, inc k z) = ψseq n z - z := by
    intro n
    induction n with
    | zero =>
        intro z
        simp [ψseq]
    | succ n ih =>
        intro z
        rw [Finset.sum_range_succ, ih]
        dsimp [inc]
        ring
  have hψseq_tendsto : ∀ z, z ∈ Metric.ball (0 : ℂ) r →
      Tendsto (fun n : ℕ => ψseq n z) atTop (nhds (ψ z)) := by
    intro z hz
    have hs := (hincSummable z hz).hasSum.tendsto_sum_nat
    have ht : Tendsto
        (fun n : ℕ => z + ∑ k ∈ Finset.range n, inc k z) atTop
        (nhds (z + ∑' k : ℕ, inc k z)) :=
      tendsto_const_nhds.add hs
    apply ht.congr'
    filter_upwards [] with n
    rw [htelescopes]
    ring
  have hψseq_shift : ∀ n z, ψseq n (g z) = μ * ψseq (n + 1) z := by
    intro n z
    dsimp [ψseq]
    rw [← Function.iterate_succ_apply g n z]
    have hc : μ * μ⁻¹ ^ (n + 1) = μ⁻¹ ^ n := by
      rw [pow_succ]
      field_simp
    rw [← mul_assoc, hc]
  have hψ_conj : Set.EqOn (ψ ∘ g) (fun z => μ * ψ z) (Metric.ball 0 r) := by
    intro z hz
    have hleft := hψseq_tendsto (g z) (hmaps hz)
    have hshiftNat : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
      simpa [Nat.succ_eq_add_one] using
        (tendsto_atTop_mono Nat.le_succ
          (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop))
    have hright : Tendsto (fun n : ℕ => μ * ψseq (n + 1) z) atTop
        (nhds (μ * ψ z)) :=
      tendsto_const_nhds.mul ((hψseq_tendsto z hz).comp hshiftNat)
    have heq : (fun n : ℕ => ψseq n (g z)) =
        (fun n : ℕ => μ * ψseq (n + 1) z) := by
      funext n
      exact hψseq_shift n z
    rw [heq] at hleft
    exact tendsto_nhds_unique hleft hright
  refine ⟨r, hr, ψ, hψAnalytic, hψ0, hψDeriv, hmaps, hψ_conj,
    hψseq_tendsto, ?_⟩
  intro hμReal hgReal
  obtain ⟨rR, hrR, hRealBall⟩ := Metric.mem_nhds_iff.mp hgReal
  let δ : ℝ := min r rR
  have hδ : 0 < δ := lt_min hr hrR
  have hδr : δ ≤ r := by dsimp [δ]; exact min_le_left _ _
  have hδR : δ ≤ rR := by dsimp [δ]; exact min_le_right _ _
  have hμEq : (μ.re : ℂ) = μ := by
    apply Complex.ext
    · simp
    · simpa using hμReal.symm
  have ofReal_re_eq {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
    apply Complex.ext
    · simp
    · simpa using hz.symm
  have hiterReal : ∀ n (t : ℝ), t ∈ Metric.ball 0 δ →
      ((g^[n]) (t : ℂ)).im = 0 := by
    intro n
    induction n with
    | zero =>
        intro t ht
        simp
    | succ n ih =>
        intro t ht
        let w : ℂ := (g^[n]) (t : ℂ)
        have htComplex : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
          apply Metric.ball_subset_ball hδr
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
        have hwData := hiter n (t : ℂ) htComplex
        have hwIm : w.im = 0 := ih t ht
        have hwEq : (w.re : ℂ) = w := ofReal_re_eq hwIm
        have htNorm : ‖(t : ℂ)‖ < δ := by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
        have hqpow : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hwNorm : ‖w‖ < rR := by
          calc
            ‖w‖ ≤ q ^ n * ‖(t : ℂ)‖ := hwData.2
            _ ≤ 1 * ‖(t : ℂ)‖ :=
              mul_le_mul_of_nonneg_right hqpow (norm_nonneg _)
            _ < δ := by simpa using htNorm
            _ ≤ rR := hδR
        have hwReBall : w.re ∈ Metric.ball (0 : ℝ) rR := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
          calc
            |w.re| = ‖(w.re : ℂ)‖ := (Complex.norm_real _).symm
            _ = ‖w‖ := congrArg norm hwEq
            _ < rR := hwNorm
        have hnext := hRealBall hwReBall
        rw [Function.iterate_succ_apply']
        change (g w).im = 0
        rw [← hwEq]
        exact hnext
  have hψseqReal : ∀ n (t : ℝ), t ∈ Metric.ball 0 δ →
      (ψseq n (t : ℂ)).im = 0 := by
    intro n t ht
    let w : ℂ := (g^[n]) (t : ℂ)
    have hwIm : w.im = 0 := hiterReal n t ht
    have hwEq : (w.re : ℂ) = w := ofReal_re_eq hwIm
    have hψseqEq : ψseq n (t : ℂ) =
        (((μ.re⁻¹ ^ n) * w.re : ℝ) : ℂ) := by
      dsimp only [ψseq]
      change μ⁻¹ ^ n * w = _
      rw [← hμEq, ← hwEq, ← Complex.ofReal_inv,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      simp only [Complex.ofReal_re]
    rw [hψseqEq, Complex.ofReal_im]
  have hincReal : ∀ n (t : ℝ), t ∈ Metric.ball 0 δ →
      (inc n (t : ℂ)).im = 0 := by
    intro n t ht
    dsimp only [inc]
    rw [Complex.sub_im, hψseqReal (n + 1) t ht, hψseqReal n t ht,
      sub_self]
  have hψReal : ∀ t : ℝ, t ∈ Metric.ball 0 δ →
      (ψ (t : ℂ)).im = 0 := by
    intro t ht
    have htComplex : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      apply Metric.ball_subset_ball hδr
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have hsummable := hincSummable (t : ℂ) htComplex
    dsimp only [ψ]
    rw [Complex.add_im, Complex.im_tsum hsummable]
    simp only [Complex.ofReal_im, zero_add]
    have hzero : (fun n : ℕ => (inc n (t : ℂ)).im) =
        (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      exact hincReal n t ht
    rw [hzero, tsum_zero]
  have hψRealEvent : ∀ᶠ t : ℝ in nhds 0,
      (ψ (t : ℂ)).im = 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht
    exact hψReal t ht
  exact hψRealEvent

