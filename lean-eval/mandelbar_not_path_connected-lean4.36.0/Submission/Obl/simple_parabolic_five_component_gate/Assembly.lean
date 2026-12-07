import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.simple_parabolic_five_component_gate.Topology
import Submission.Obl.simple_parabolic_five_component_gate.Persistence
import Submission.Obl.simple_parabolic_five_component_gate.Attracting
import Submission.Obl.simple_parabolic_five_component_gate.Estimates
import Submission.Obl.simple_parabolic_five_component_gate.Fold
import Submission.Obl.simple_parabolic_five_component_gate.Param
import Submission.Obl.simple_parabolic_five_component_gate.Transversal

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Assembly of the component gate

Let `H` be the component of the attracting period-five locus containing `cW`.

1. `H ⊆ Good`: for every parameter of `H` the critical fifth-return orbit stays in the
   quadratic-like disk `ball 0 rV` and converges to an attracting fifth-return fixed point of
   `ball 0 r0`. The set `Good` is open (a contracting disk around an attracting fixed point
   persists), relatively closed in the attracting locus (quadratic-like margin, localization,
   and convergence of the critical orbit to the attracting cycle), and contains `cW`.
2. At a frontier point `c` of `H` with the parabolic data, the critical orbit therefore stays in
   the closed disk, so the point `z₄ = f_c^4 z` of the parabolic cycle lies near `0`; the
   explicit transversality estimate applies there.
3. The local fold then shows that parameters near `c` with a fifth-return fixed point near `z`
   are limits of parameters with an attracting one; the parametrization by the fixed point puts
   the latter in `H`.
-/

open Set Filter Function Metric
open scoped Topology ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.simple_parabolic_five_component_gate

open Submission.Seed.Mandelbar (cW)

/-! ### Fixed points along the cycle -/

theorem fixed_tantibar {a w : ℂ} (hw : (Tantibar a)^[5] w = w) :
    (Tantibar a)^[5] (Tantibar a w) = Tantibar a w := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hw]

theorem fixed_iterate {a w : ℂ} (hw : (Tantibar a)^[5] w = w) (j : ℕ) :
    (Tantibar a)^[5] ((Tantibar a)^[j] w) = (Tantibar a)^[j] w := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hw]

/-- The multiplier of the tenth iterate has the same modulus along a fifth-return cycle. -/
theorem norm_deriv_ten_tantibar {a w : ℂ} (hw : (Tantibar a)^[5] w = w) :
    ‖deriv ((Tantibar a)^[10]) (Tantibar a w)‖ = ‖deriv ((Tantibar a)^[10]) w‖ := by
  rw [Param.norm_deriv_ten_eq (fixed_tantibar hw), Param.norm_deriv_ten_eq hw]
  have e1 : (Tantibar a)^[1] (Tantibar a w) = (Tantibar a)^[2] w := rfl
  have e2 : (Tantibar a)^[2] (Tantibar a w) = (Tantibar a)^[3] w := rfl
  have e3 : (Tantibar a)^[3] (Tantibar a w) = (Tantibar a)^[4] w := rfl
  have e4 : (Tantibar a)^[4] (Tantibar a w) = w := by
    rw [← Function.iterate_succ_apply]; exact hw
  have e0 : Tantibar a w = (Tantibar a)^[1] w := rfl
  simp only [Param.Nprod, e1, e2, e3, e4]
  rw [e0]
  ring

theorem norm_deriv_ten_iterate {a w : ℂ} (hw : (Tantibar a)^[5] w = w) (j : ℕ) :
    ‖deriv ((Tantibar a)^[10]) ((Tantibar a)^[j] w)‖ = ‖deriv ((Tantibar a)^[10]) w‖ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', norm_deriv_ten_tantibar (fixed_iterate hw j), ih]

open Submission.Obl.nonsymmetric_parabolic_five_witness in
/-- At a fifth-return fixed point the multiplier of the tenth iterate is a nonnegative real. -/
theorem deriv_ten_eq_normSq {a w : ℂ} (hw : (Tantibar a)^[5] w = w) :
    deriv ((Tantibar a)^[10]) w = ((Complex.normSq (jet a w 5).a : ℝ) : ℂ) := by
  rw [deriv_ten, show (10 : ℕ) = 5 + 5 from rfl, jet_slope_add]
  have hv : (jet a w 5).v = w := by rw [jet_value]; exact hw
  rw [hv]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Complex.conj_conj]
  exact Complex.mul_conj _

theorem deriv_ten_eq_one {a w : ℂ} (hw : (Tantibar a)^[5] w = w)
    (hm : ‖deriv ((Tantibar a)^[10]) w‖ = 1) : deriv ((Tantibar a)^[10]) w = 1 := by
  rw [deriv_ten_eq_normSq hw] at hm ⊢
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)] at hm
  rw [hm, Complex.ofReal_one]

/-- Fifth-return fixed points in the quadratic-like disk have exact period five. -/
theorem exact_period_of_small {a w : ℂ} (ha : ‖a - cW‖ ≤ rhoB) (hw : ‖w‖ ≤ rV) :
    ∀ n : ℕ, 0 < n → n < 5 → (Tantibar a)^[n] w ≠ w := by
  intro n hn0 hn5 h
  have := leave_disk ha hw n hn0 (by omega)
  rw [h] at this
  linarith

/-! ### Contraction near an attracting fixed point -/

theorem norm_iterate_sub (a w w' : ℂ) (n : ℕ) :
    ‖(Tantibar a)^[n] w - (Tantibar a)^[n] w'‖ =
      ‖w - w'‖ * ∏ k ∈ Finset.range n, ‖(Tantibar a)^[k] w + (Tantibar a)^[k] w'‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Submission.Seed.Mandelbar.norm_tantibar_sub, ih, Finset.prod_range_succ]
    ring

/-- The Lipschitz factor of the fifth return between two points. -/
noncomputable def lam (a w w' : ℂ) : ℝ :=
  ∏ k ∈ Finset.range 5, ‖(Tantibar a)^[k] w + (Tantibar a)^[k] w'‖

theorem continuous_lam : Continuous (fun x : ℂ × ℂ × ℂ => lam x.1 x.2.1 x.2.2) := by
  unfold lam
  apply continuous_finsetProd
  intro k _
  have h1 : Continuous (fun x : ℂ × ℂ × ℂ => (Tantibar x.1)^[k] x.2.1) :=
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar k).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous (fun x : ℂ × ℂ × ℂ => (Tantibar x.1)^[k] x.2.2) :=
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar k).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (h1.add h2).norm

theorem lam_diag (a w : ℂ) : lam a w w = 32 * (‖w‖ * Param.Nprod a w) := by
  have h2 : ∀ x : ℂ, ‖x + x‖ = 2 * ‖x‖ := fun x => by
    rw [← two_mul, norm_mul, Complex.norm_ofNat]
  simp only [lam, Finset.prod_range_succ, Finset.prod_range_zero, h2, Param.Nprod,
    Function.iterate_zero_apply]
  ring

theorem norm_deriv_ten_eq_lam {a w : ℂ} (hw : (Tantibar a)^[5] w = w) :
    ‖deriv ((Tantibar a)^[10]) w‖ = lam a w w ^ 2 := by
  rw [Param.norm_deriv_ten_eq hw, lam_diag]

theorem lam_nonneg (a w w' : ℂ) : 0 ≤ lam a w w' := by
  unfold lam
  exact Finset.prod_nonneg fun k _ => norm_nonneg _

/-- A contracting disk around an attracting fifth-return fixed point, which persists for nearby
parameters together with a continued attracting fixed point attracting the whole disk. -/
theorem attracting_trap {a₀ p : ℂ} (hp : (Tantibar a₀)^[5] p = p)
    (hatt : ‖deriv ((Tantibar a₀)^[10]) p‖ < 1) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ ∀ᶠ a in 𝓝 a₀,
      MapsTo ((Tantibar a)^[5]) (closedBall p s) (closedBall p s) ∧
      ∃ q ∈ closedBall p s, (Tantibar a)^[5] q = q ∧ ‖deriv ((Tantibar a)^[10]) q‖ < 1 ∧
        ∀ w ∈ closedBall p s,
          Tendsto (fun n : ℕ => ((Tantibar a)^[5])^[n] w) atTop (𝓝 q) := by
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ L : ℝ, lam a₀ p p = L := ⟨_, rfl⟩
  have hΛ₀n : 0 ≤ Λ₀ := hΛ₀ ▸ lam_nonneg _ _ _
  have hΛ₀1 : Λ₀ < 1 := by
    rw [norm_deriv_ten_eq_lam hp, hΛ₀] at hatt
    nlinarith
  obtain ⟨θ, hθ⟩ : ∃ t : ℝ, t = (1 + Λ₀) / 2 := ⟨_, rfl⟩
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hθΛ : Λ₀ < θ := by rw [hθ]; linarith
  have hθ0 : 0 < θ := by linarith
  -- continuity of the Lipschitz factor
  have hev : ∀ᶠ x : ℂ × ℂ × ℂ in 𝓝 (a₀, p, p), lam x.1 x.2.1 x.2.2 < θ := by
    have hc : ContinuousAt (fun x : ℂ × ℂ × ℂ => lam x.1 x.2.1 x.2.2) (a₀, p, p) :=
      continuous_lam.continuousAt
    have hlt : lam a₀ p p < θ := hΛ₀ ▸ hθΛ
    exact hc.eventually (gt_mem_nhds hlt)
  obtain ⟨η, hη, hηΛ⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨s, hs⟩ : ∃ t : ℝ, t = min s₀ (η / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact lt_min hs₀ (by linarith)
  have hsη : s ≤ η / 2 := by rw [hs]; exact min_le_right _ _
  refine ⟨s, hs0, by rw [hs]; exact min_le_left _ _, ?_⟩
  -- the continued fixed point
  have hne : deriv ((Tantibar a₀)^[10]) p ≠ 1 := by
    intro h
    rw [h, norm_one] at hatt
    exact lt_irrefl _ hatt
  obtain ⟨P, hP, hPc, hPfix⟩ := five_fixed_continuation hp hne
  have hrad : 0 < (1 - θ) * s / 2 := by
    have := mul_pos (sub_pos.2 hθ1) hs0
    linarith
  have hPev : ∀ᶠ a in 𝓝 a₀, dist (P a) p < (1 - θ) * s / 2 := by
    have h := hPc.eventually (Metric.ball_mem_nhds (P a₀) hrad)
    rw [hP] at h
    exact h
  have hdist : ∀ᶠ a in 𝓝 a₀, dist a a₀ < η / 2 := Metric.ball_mem_nhds a₀ (by linarith)
  filter_upwards [hPev, hdist, hPfix] with a hPa haa hPfa
  -- the Lipschitz estimate on the disk
  have hlip : ∀ w ∈ closedBall p s, ∀ w' ∈ closedBall p s,
      ‖(Tantibar a)^[5] w - (Tantibar a)^[5] w'‖ ≤ θ * ‖w - w'‖ := by
    intro w hw w' hw'
    rw [norm_iterate_sub]
    have hl : lam a w w' < θ := by
      rw [mem_closedBall] at hw hw'
      refine hηΛ (y := (a, w, w')) ?_
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
    have h := mul_le_mul_of_nonneg_left hl.le (norm_nonneg (w - w'))
    change ‖w - w'‖ * lam a w w' ≤ θ * ‖w - w'‖
    linarith
  have hPa' : ‖P a - p‖ < (1 - θ) * s / 2 := by rwa [← dist_eq_norm]
  have hqball : P a ∈ closedBall p s := by
    rw [mem_closedBall, dist_eq_norm]
    have : (1 - θ) * s / 2 ≤ s := by nlinarith
    linarith
  have hmaps : MapsTo ((Tantibar a)^[5]) (closedBall p s) (closedBall p s) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hlip w hw (P a) hqball
    rw [hPfa] at h1
    have hw' : ‖w - p‖ ≤ s := by rwa [mem_closedBall, dist_eq_norm] at hw
    have h2 : ‖w - P a‖ ≤ s + (1 - θ) * s / 2 := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub w p (P a)
      have h4 : ‖p - P a‖ = ‖P a - p‖ := norm_sub_rev _ _
      linarith
    have h5 := norm_sub_le_norm_sub_add_norm_sub ((Tantibar a)^[5] w) (P a) p
    have h6 := mul_le_mul_of_nonneg_left h2 hθ0.le
    have key : θ * (s + (1 - θ) * s / 2) + (1 - θ) * s / 2 ≤ s := by
      nlinarith [mul_nonneg (sq_nonneg (1 - θ)) hs0.le]
    linarith
  refine ⟨hmaps, P a, hqball, hPfa, ?_, ?_⟩
  · rw [norm_deriv_ten_eq_lam hPfa]
    have hl : lam a (P a) (P a) < θ := by
      rw [mem_closedBall] at hqball
      refine hηΛ (y := (a, P a, P a)) ?_
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
    have := lam_nonneg a (P a) (P a)
    nlinarith
  · intro w hw
    have hbound : ∀ n : ℕ, ‖((Tantibar a)^[5])^[n] w - P a‖ ≤ θ ^ n * ‖w - P a‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hin : ((Tantibar a)^[5])^[n] w ∈ closedBall p s := hmaps.iterate n hw
        have h1 := hlip _ hin (P a) hqball
        rw [hPfa] at h1
        calc ‖(Tantibar a)^[5] (((Tantibar a)^[5])^[n] w) - P a‖
            ≤ θ * ‖((Tantibar a)^[5])^[n] w - P a‖ := h1
          _ ≤ θ * (θ ^ n * ‖w - P a‖) := mul_le_mul_of_nonneg_left ih hθ0.le
          _ = θ ^ (n + 1) * ‖w - P a‖ := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => θ ^ n * ‖w - P a‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const ‖w - P a‖
    exact squeeze_zero (fun n => norm_nonneg _) hbound hlim

/-! ### The good set -/

/-- Parameters whose critical fifth-return orbit stays in `ball 0 rV` and converges to an
attracting fifth-return fixed point of `ball 0 r0`. -/
def Good : Set ℂ :=
  {a | ‖a - cW‖ < rhoB ∧ (∀ n : ℕ, ‖(Tantibar a)^[5 * n] 0‖ < rV) ∧
    ∃ p : ℂ, ‖p‖ < r0 ∧ (Tantibar a)^[5] p = p ∧ ‖deriv ((Tantibar a)^[10]) p‖ < 1 ∧
      Tendsto (fun n : ℕ => (Tantibar a)^[5 * n] 0) atTop (𝓝 p)}

theorem continuous_crit (n : ℕ) : Continuous (fun a : ℂ => (Tantibar a)^[n] 0) :=
  (Submission.Seed.Mandelbar.continuous_iterate_tantibar n).comp
    (continuous_id.prodMk continuous_const)

theorem iterate_five_mul (a w : ℂ) (n : ℕ) :
    (Tantibar a)^[5 * n] w = ((Tantibar a)^[5])^[n] w := by
  rw [Function.iterate_mul]

theorem iterate_five_mul_add (a w : ℂ) (m N : ℕ) :
    (Tantibar a)^[5 * (m + N)] w = ((Tantibar a)^[5])^[m] ((Tantibar a)^[5 * N] w) := by
  rw [show 5 * (m + N) = 5 * m + 5 * N by ring, Function.iterate_add_apply, iterate_five_mul]

theorem isOpen_Good : IsOpen Good := by
  rw [isOpen_iff_mem_nhds]
  rintro a₀ ⟨ha₀, horb, p, hp, hfix, hatt, hlim⟩
  have hs₀ : 0 < (r0 - ‖p‖) / 2 := by linarith
  obtain ⟨s, hs, hss₀, htrap⟩ := attracting_trap hfix hatt hs₀
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) s hs
  have hN' : (Tantibar a₀)^[5 * N] 0 ∈ ball p s := hN N le_rfl
  have hE1 : ∀ᶠ a in 𝓝 a₀, ‖a - cW‖ < rhoB := by
    have : ball cW rhoB ∈ 𝓝 a₀ := isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])
    filter_upwards [this] with a ha
    rwa [mem_ball, dist_eq_norm] at ha
  have hE3 : ∀ᶠ a in 𝓝 a₀, (Tantibar a)^[5 * N] 0 ∈ ball p s :=
    (continuous_crit (5 * N)).continuousAt.eventually (isOpen_ball.mem_nhds hN')
  have hE4 : ∀ᶠ a in 𝓝 a₀, ∀ n ∈ Finset.range (N + 1), ‖(Tantibar a)^[5 * n] 0‖ < rV := by
    rw [Filter.eventually_all_finset]
    intro n _
    exact (continuous_crit (5 * n)).norm.continuousAt.eventually (gt_mem_nhds (horb n))
  filter_upwards [hE1, hE3, hE4, htrap] with a h1 h3 h4 ⟨hmaps, q, hq, hqfix, hqatt, hqlim⟩
  have hpq : ∀ w ∈ closedBall p s, ‖w‖ < r0 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := norm_le_norm_add_norm_sub' w p
    rw [norm_sub_rev] at this
    linarith [norm_sub_rev w p]
  have hrv : r0 < rV := r0_lt_rV
  have hlate : ∀ m : ℕ, (Tantibar a)^[5 * (m + N)] 0 ∈ closedBall p s := by
    intro m
    rw [iterate_five_mul_add]
    exact hmaps.iterate m (ball_subset_closedBall h3)
  refine ⟨h1, ?_, q, hpq q hq, hqfix, hqatt, ?_⟩
  · intro n
    by_cases hn : n ≤ N
    · exact h4 n (Finset.mem_range.2 (by omega))
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      exact (hpq _ (hlate m)).trans hrv
  · rw [← Filter.tendsto_add_atTop_iff_nat N]
    have := hqlim _ (ball_subset_closedBall h3)
    refine this.congr fun m => ?_
    rw [iterate_five_mul_add]

/-- The closed set of parameters of the disk with a non-repelling fifth-return fixed point in
`closedBall 0 r0`. -/
def Kset : Set ℂ :=
  {a | ‖a - cW‖ ≤ rhoB ∧ ∃ q : ℂ, ‖q‖ ≤ r0 ∧ (Tantibar a)^[5] q = q ∧
    ‖deriv ((Tantibar a)^[10]) q‖ ≤ 1}

theorem isClosed_Kset : IsClosed Kset := by
  set Kp : Set (ℂ × ℂ) := {x | ‖x.1 - cW‖ ≤ rhoB ∧ ‖x.2‖ ≤ r0 ∧
    (Tantibar x.1)^[5] x.2 = x.2 ∧ ‖deriv ((Tantibar x.1)^[10]) x.2‖ ≤ 1} with hKp
  have hder : Continuous (fun x : ℂ × ℂ => deriv ((Tantibar x.1)^[10]) x.2) :=
    continuous_deriv_even 5
  have hclosed : IsClosed Kp := by
    refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))
    · exact isClosed_le (continuous_fst.sub continuous_const).norm continuous_const
    · exact isClosed_le continuous_snd.norm continuous_const
    · exact isClosed_eq (Submission.Seed.Mandelbar.continuous_iterate_tantibar 5) continuous_snd
    · exact isClosed_le hder.norm continuous_const
  have hbdd : Bornology.IsBounded Kp := by
    refine (Metric.isBounded_closedBall (x := ((cW, 0) : ℂ × ℂ)) (r := rhoB + r0)).subset ?_
    rintro x ⟨h1, h2, -, -⟩
    rw [mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero]
    have := rhoB_pos.le
    have := r0_pos.le
    exact max_le (by linarith) (by linarith)
  have hcpt : IsCompact Kp := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have heq : Kset = Prod.fst '' Kp := by
    ext a
    constructor
    · rintro ⟨ha, q, hq, hqf, hqm⟩
      exact ⟨(a, q), ⟨ha, hq, hqf, hqm⟩, rfl⟩
    · rintro ⟨x, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨h1, x.2, h2, h3, h4⟩
  rw [heq]
  exact (hcpt.image continuous_fst).isClosed

/-- Parameters whose critical fifth-return orbit stays in `closedBall 0 rV`. -/
def Orb : Set ℂ := {a | ∀ n : ℕ, ‖(Tantibar a)^[5 * n] 0‖ ≤ rV}

theorem isClosed_Orb : IsClosed Orb := by
  have : Orb = ⋂ n : ℕ, {a : ℂ | ‖(Tantibar a)^[5 * n] 0‖ ≤ rV} := by
    ext a
    simp [Orb]
  rw [this]
  exact isClosed_iInter fun n => isClosed_le (continuous_crit (5 * n)).norm continuous_const

theorem Good_subset : Good ⊆ Kset ∩ Orb := by
  rintro a ⟨ha, horb, p, hp, hfix, hatt, -⟩
  exact ⟨⟨ha.le, p, hp.le, hfix, hatt.le⟩, fun n => (horb n).le⟩

theorem closure_Good_subset : closure Good ⊆ Kset ∩ Orb :=
  closure_minimal Good_subset (isClosed_Kset.inter isClosed_Orb)

/-- Relative closedness of `Good` in the attracting locus. -/
theorem mem_Good_of_closure {a : ℂ} (hcl : a ∈ closure Good) (hA : a ∈ attractingFive) :
    a ∈ Good := by
  obtain ⟨⟨haB, q, hq, hqfix, -⟩, horb⟩ := closure_Good_subset hcl
  have haL : ‖a - cW‖ ≤ rhoL := param_localize haB hq hqfix
  have hg0 : ‖(Tantibar a)^[5] 0‖ ≤ gB := g0_small haB hq hqfix
  have horb' : ∀ n : ℕ, ‖(Tantibar a)^[5 * n] 0‖ < rV := by
    intro n
    rcases (horb n).lt_or_eq with h | h
    · exact h
    · exfalso
      have hm := quad_margin haL hg0 h
      have h2 : (Tantibar a)^[5] ((Tantibar a)^[5 * n] 0) = (Tantibar a)^[5 * (n + 1)] 0 := by
        rw [← Function.iterate_add_apply]
        congr 1
        ring
      rw [h2] at hm
      linarith [horb (n + 1)]
  obtain ⟨p, hpfix, -, hpatt⟩ := hA
  obtain ⟨j, -, hlim⟩ := critical_orbit_tendsto_of_attracting hpfix hpatt
  have hp'fix := fixed_iterate hpfix j
  have hp'att : ‖deriv ((Tantibar a)^[10]) ((Tantibar a)^[j] p)‖ < 1 := by
    rw [norm_deriv_ten_iterate hpfix j]; exact hpatt
  have hp'V : ‖(Tantibar a)^[j] p‖ ≤ rV :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun n => (horb' n).le
  have hp'small := nonrepelling_small haB hp'V hp'fix hp'att.le
  refine ⟨lt_of_le_of_lt haL rhoL_lt_rhoB, horb', (Tantibar a)^[j] p, ?_, hp'fix, hp'att, hlim⟩
  calc ‖(Tantibar a)^[j] p‖ ≤ 9 / 250 := hp'small
    _ < r0 := by norm_num [r0]

open Submission.Seed.Mandelbar in
theorem cW_mem_Good : cW ∈ Good := by
  obtain ⟨p, hp, hpfix, hpatt, hlim, hbd⟩ := base_attracting
  refine ⟨by simpa using rhoB_pos, fun n => (hbd n).trans_lt (by norm_num [rV]),
    p, hp.trans_lt (by norm_num [r0]), hpfix, hpatt, hlim⟩

theorem Good_subset_attracting : Good ⊆ attractingFive := by
  rintro a ⟨ha, -, p, hp, hfix, hatt, -⟩
  exact ⟨p, hfix, exact_period_of_small ha.le (hp.le.trans r0_lt_rV.le), hatt⟩

/-- The marked component lies in the good set. -/
theorem component_subset_Good : connectedComponentIn attractingFive cW ⊆ Good := by
  have hcWA : cW ∈ attractingFive := Good_subset_attracting cW_mem_Good
  refine IsPreconnected.subset_left_of_subset_union isOpen_Good isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_
    ⟨cW, mem_connectedComponentIn hcWA, cW_mem_Good⟩ isPreconnected_connectedComponentIn
  intro a ha
  by_cases h : a ∈ closure Good
  · exact Or.inl (mem_Good_of_closure h (connectedComponentIn_subset _ _ ha))
  · exact Or.inr h

/-! ### Attracting parameters near `cW` belong to the marked component -/

open Submission.Seed.Mandelbar in
theorem mem_component_of_attracting {a p : ℂ} (ha : ‖a - cW‖ ≤ rhoB) (hp : ‖p‖ ≤ r0)
    (hfix : (Tantibar a)^[5] p = p) (hatt : ‖deriv ((Tantibar a)^[10]) p‖ < 1) :
    a ∈ connectedComponentIn attractingFive cW := by
  obtain ⟨c₀, hc₀⟩ := exists_center_joined
  obtain ⟨pW, hpW, hpWfix, hpWatt, -, -⟩ := base_attracting
  obtain ⟨S₁, hS₁, hS₁A, haS₁, hc₀S₁⟩ := hc₀ a p ha hp hfix hatt
  obtain ⟨S₂, hS₂, hS₂A, hcWS₂, hc₀S₂⟩ := hc₀ cW pW (by simpa using rhoB_pos.le)
    (hpW.trans (by norm_num [r0])) hpWfix hpWatt
  have hS : IsPreconnected (S₁ ∪ S₂) := IsPreconnected.union c₀ hc₀S₁ hc₀S₂ hS₁ hS₂
  exact hS.subset_connectedComponentIn (Or.inr hcWS₂) (union_subset hS₁A hS₂A) (Or.inl haS₁)

/-! ### The gate -/

open Submission.Seed.Mandelbar in
theorem gate {c z : ℂ}
    (hc : c ∈ frontier (connectedComponentIn attractingFive cW))
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hlim : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ c' : ℂ, dist c' c < r →
      c' ∉ closure (connectedComponentIn attractingFive cW) →
      ∀ w : ℂ, dist w z < r → (Tantibar c')^[5] w ≠ w := by
  set H := connectedComponentIn attractingFive cW with hH
  have hcl : c ∈ closure Good := closure_mono component_subset_Good hc.1
  obtain ⟨⟨hcB, q, hq, hqfix, -⟩, horb⟩ := closure_Good_subset hcl
  have hcL : ‖c - cW‖ ≤ rhoL := param_localize hcB hq hqfix
  -- the point of the parabolic cycle near the critical point
  set z₄ := (Tantibar c)^[4] z with hz₄def
  have hz₄fix : (Tantibar c)^[5] z₄ = z₄ := fixed_iterate hfix 4
  have hc0 : Tantibar c 0 = c := by simp [Tantibar]
  have hz₄lim : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] 0) atTop (𝓝 z₄) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hcont : Continuous ((Tantibar c)^[4]) :=
      (Submission.Obl.parabolic_characteristic_component_properties.continuous_tantibar c).iterate 4
    refine ((hcont.tendsto z).comp hlim).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [show 5 * (n + 1) = 4 + (5 * n + 1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, hc0]
  have hz₄V : ‖z₄‖ ≤ rV := le_of_tendsto' ((continuous_norm.tendsto _).comp hz₄lim) horb
  have hz₄m : ‖deriv ((Tantibar c)^[10]) z₄‖ = 1 := by
    rw [norm_deriv_ten_iterate hfix 4, hd1, norm_one]
  have hz₄small : ‖z₄‖ ≤ 9 / 250 := nonrepelling_small hcB hz₄V hz₄fix hz₄m.le
  have hz₄r0 : ‖z₄‖ ≤ r0 := hz₄small.trans (by norm_num [r0])
  have hz₄d1 : deriv ((Tantibar c)^[10]) z₄ = 1 := deriv_ten_eq_one hz₄fix hz₄m
  have hz : Tantibar c z₄ = z := by
    rw [hz₄def, ← Function.iterate_succ_apply' (Tantibar c) 4 z]
    exact hfix
  have htr := transversal hcL hz₄r0 hz₄fix hz₄d1
  rw [hz] at htr
  -- radius keeping the fourth iterate in `closedBall 0 r0`
  have hcont4 : ContinuousAt (fun x : ℂ × ℂ => (Tantibar x.1)^[4] x.2) (c, z) :=
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar 4).continuousAt
  have hgap : 0 < r0 - 9 / 250 := by norm_num [r0]
  obtain ⟨ρ₁, hρ₁, hρ₁c⟩ := Metric.continuousAt_iff.1 hcont4 (r0 - 9 / 250) hgap
  set ρ := min ρ₁ (rhoB - rhoL) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ (by linarith [rhoL_lt_rhoB])
  obtain ⟨ε, hε, hfold⟩ := fold_closure hfix hd1 hd2 htr ρ hρ0
  -- the attracting parameters produced by the fold belong to `H`
  have hsub : {a' : ℂ | dist a' c < ρ ∧ ∃ w' : ℂ, dist w' z < ρ ∧
      (Tantibar a')^[5] w' = w' ∧ ‖deriv ((Tantibar a')^[10]) w'‖ < 1} ⊆ H := by
    rintro a' ⟨ha', w', hw', hw'fix, hw'att⟩
    have ha'B : ‖a' - cW‖ ≤ rhoB := by
      have h1 : ‖a' - cW‖ ≤ ‖a' - c‖ + ‖c - cW‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 : ‖a' - c‖ < ρ := by rwa [← dist_eq_norm]
      have h3 : ρ ≤ rhoB - rhoL := min_le_right _ _
      linarith
    have hp' : ‖(Tantibar a')^[4] w'‖ ≤ r0 := by
      have hd : dist ((a', w') : ℂ × ℂ) (c, z) < ρ₁ := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le ha' (min_le_left _ _))
          (lt_of_lt_of_le hw' (min_le_left _ _))
      have h1 := hρ₁c hd
      simp only at h1
      rw [← hz₄def, dist_eq_norm] at h1
      have h2 := norm_le_norm_add_norm_sub' ((Tantibar a')^[4] w') z₄
      linarith
    exact mem_component_of_attracting ha'B hp' (fixed_iterate hw'fix 4)
      (by rw [norm_deriv_ten_iterate hw'fix 4]; exact hw'att)
  refine ⟨ε, hε, fun c' hc' hnot w hw hw5 => hnot ?_⟩
  exact closure_mono hsub (hfold c' w hc' hw hw5)

end Submission.Obl.simple_parabolic_five_component_gate
