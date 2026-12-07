import Submission.Port.RealIrreducible
import Submission.Obl.root_parabolic_basin_boettcher
import Submission.Seed.Mandelbar.Basic

/-!
# The Green function from the exterior Böttcher coordinate

o067 supplies, for every `c` in the tricorn with `c ≠ 0`, a conformal coordinate `b` on the
escaping set with `b (T̄_c w) = (conj (b w))²` and `b w / w → 1`. Its logarithmic modulus is the
Green function (escape rate). We record the properties used by the comparison arguments:
positivity exactly on the escaping set, the functional equation, logarithmic growth, continuity on
the whole plane, and boundedness of sublevel sets.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff
  escapes_iff_exists_large)

/-- The properties of the normalized exterior Böttcher coordinate. -/
structure IsBoettcher (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) : Prop where
  source_eq : b.source = {w | Escapes c w}
  target_eq : b.target = {w : ℂ | 1 < ‖w‖}
  analytic : AnalyticOnNhd ℂ (fun w => b w) b.source
  symm_analytic : AnalyticOnNhd ℂ (fun w => b.symm w) b.target
  conj_sq : ∀ w ∈ b.source, b (Tantibar c w) = (conj (b w)) ^ 2
  ratio : Tendsto (fun w : ℂ => b w / w) (cocompact ℂ) (𝓝 1)

theorem exists_isBoettcher {c : ℂ} (hc : c ∈ Mandelbar) (hcn : c ≠ 0) :
    ∃ b : OpenPartialHomeomorph ℂ ℂ, IsBoettcher c b := by
  obtain ⟨b, h1, h2, h3, h4, h5, h6⟩ :=
    Submission.Obl.root_parabolic_basin_boettcher.exterior_boettcher hc hcn
  exact ⟨b, ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- The parameters of the o062 setting are in the tricorn and nonzero, for `c` and for `conj c`. -/
theorem exists_isBoettcher_pair {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    (∃ b : OpenPartialHomeomorph ℂ ℂ, IsBoettcher c b) ∧
      ∃ b : OpenPartialHomeomorph ℂ ℂ, IsBoettcher (conj c) b := by
  have hcM : c ∈ Mandelbar :=
    Submission.Obl.root_parabolic_basin_boettcher.mem_mandelbar_of_fifth_tendsto hconv
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := @hinj 0 1 (by simp [Tantibar])
    exact absurd h (by norm_num)
  exact ⟨exists_isBoettcher hcM hc0, exists_isBoettcher
    (Submission.Seed.Mandelbar.mandelbar_conj hcM) ((map_ne_zero _).mpr hc0)⟩

/-- The Green function (escape rate) attached to a Böttcher coordinate. -/
noncomputable def green (c : ℂ) (b : ℂ → ℂ) : ℂ → ℝ :=
  Set.indicator {w | Escapes c w} (fun w => Real.log ‖b w‖)

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

lemma green_of_escapes {w : ℂ} (hw : Escapes c w) : green c b w = Real.log ‖b w‖ :=
  Set.indicator_of_mem (s := {w | Escapes c w}) hw _

lemma green_of_not_escapes {w : ℂ} (hw : ¬ Escapes c w) : green c b w = 0 :=
  Set.indicator_of_notMem (s := {w | Escapes c w}) hw _

lemma IsBoettcher.mem_source (hb : IsBoettcher c b) {w : ℂ} (hw : Escapes c w) : w ∈ b.source := by
  rw [hb.source_eq]; exact hw

lemma IsBoettcher.one_lt_norm (hb : IsBoettcher c b) {w : ℂ} (hw : Escapes c w) : 1 < ‖b w‖ := by
  have h := b.map_source (hb.mem_source hw)
  rw [hb.target_eq] at h
  exact h

lemma IsBoettcher.green_pos (hb : IsBoettcher c b) {w : ℂ} (hw : Escapes c w) :
    0 < green c b w := by
  rw [green_of_escapes hw]
  exact Real.log_pos (hb.one_lt_norm hw)

lemma IsBoettcher.green_nonneg (hb : IsBoettcher c b) (w : ℂ) : 0 ≤ green c b w := by
  by_cases hw : Escapes c w
  · exact (hb.green_pos hw).le
  · rw [green_of_not_escapes hw]

lemma IsBoettcher.escapes_iff_green_pos (hb : IsBoettcher c b) {w : ℂ} :
    Escapes c w ↔ 0 < green c b w := by
  refine ⟨hb.green_pos, fun h => ?_⟩
  by_contra hw
  rw [green_of_not_escapes hw] at h
  exact lt_irrefl _ h

lemma IsBoettcher.green_tantibar (hb : IsBoettcher c b) (w : ℂ) :
    green c b (Tantibar c w) = 2 * green c b w := by
  by_cases hw : Escapes c w
  · have hw' : Escapes c (Tantibar c w) := (escapes_apply_iff c w).mpr hw
    rw [green_of_escapes hw', green_of_escapes hw, hb.conj_sq w (hb.mem_source hw), norm_pow,
      Complex.norm_conj, Real.log_pow]
    push_cast
    ring
  · have hw' : ¬ Escapes c (Tantibar c w) := fun h => hw ((escapes_apply_iff c w).mp h)
    rw [green_of_not_escapes hw', green_of_not_escapes hw, mul_zero]

lemma IsBoettcher.green_iterate (hb : IsBoettcher c b) (n : ℕ) (w : ℂ) :
    green c b ((Tantibar c)^[n] w) = 2 ^ n * green c b w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', hb.green_tantibar, ih, pow_succ]
    ring

/-- Near infinity the Böttcher coordinate is comparable to the identity. -/
lemma IsBoettcher.exists_norm_bounds (hb : IsBoettcher c b) :
    ∃ R : ℝ, ‖c‖ + 3 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ → ‖w‖ / 2 ≤ ‖b w‖ ∧ ‖b w‖ ≤ 2 * ‖w‖ := by
  have hev : ∀ᶠ w in cocompact ℂ, ‖b w / w - 1‖ < 1 / 2 := by
    have := hb.ratio
    rw [Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this (1 / 2) (by norm_num)
  rw [← Metric.cobounded_eq_cocompact, Filter.hasBasis_cobounded_norm.eventually_iff] at hev
  obtain ⟨R0, -, hR0⟩ := hev
  refine ⟨max R0 (‖c‖ + 4), by linarith [le_max_right R0 (‖c‖ + 4)], fun w hw => ?_⟩
  have hw0 : R0 ≤ ‖w‖ := (le_max_left _ _).trans hw
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by linarith [norm_nonneg c]) ((le_max_right _ _).trans hw)
  have h := hR0 (show w ∈ {x : ℂ | R0 ≤ ‖x‖} from hw0)
  have hwne : w ≠ 0 := norm_pos_iff.mp hwpos
  have hq : ‖b w / w‖ = ‖b w‖ / ‖w‖ := norm_div _ _
  have h1 : ‖b w / w‖ ≤ 1 + 1 / 2 := by
    calc ‖b w / w‖ = ‖(b w / w - 1) + 1‖ := by ring_nf
      _ ≤ ‖b w / w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
  have h2 : 1 - 1 / 2 ≤ ‖b w / w‖ := by
    have : ‖(1 : ℂ)‖ ≤ ‖b w / w‖ + ‖b w / w - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖b w / w - (b w / w - 1)‖ := by ring_nf
        _ ≤ ‖b w / w‖ + ‖b w / w - 1‖ := norm_sub_le _ _
    rw [norm_one] at this
    linarith
  rw [hq, div_le_iff₀ hwpos] at h1
  rw [hq, le_div_iff₀ hwpos] at h2
  constructor <;> linarith

lemma escapes_of_large {w : ℂ} (hw : ‖c‖ + 3 < ‖w‖) : Escapes c w :=
  (escapes_iff_exists_large c w).mpr ⟨0, by simpa using hw⟩

/-- Logarithmic growth of the Green function. -/
lemma IsBoettcher.green_log_bounds (hb : IsBoettcher c b) :
    ∃ R : ℝ, ‖c‖ + 3 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      Real.log ‖w‖ - Real.log 2 ≤ green c b w ∧ green c b w ≤ Real.log ‖w‖ + Real.log 2 := by
  obtain ⟨R, hR, hRb⟩ := hb.exists_norm_bounds
  refine ⟨R, hR, fun w hw => ?_⟩
  have hesc : Escapes c w := escapes_of_large (lt_of_lt_of_le hR hw)
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by linarith [norm_nonneg c]) hw
  obtain ⟨h1, h2⟩ := hRb w hw
  rw [green_of_escapes hesc]
  have hbpos : 0 < ‖b w‖ := lt_of_lt_of_le (by positivity) h1
  constructor
  · rw [← Real.log_div hwpos.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) h1
  · rw [← Real.log_mul hwpos.ne' two_ne_zero, mul_comm]
    exact Real.log_le_log hbpos h2

/-- Sublevel sets of the Green function are bounded. -/
lemma IsBoettcher.isBounded_sublevel (hb : IsBoettcher c b) (M : ℝ) :
    Bornology.IsBounded {w : ℂ | green c b w ≤ M} := by
  obtain ⟨R, -, hR⟩ := hb.green_log_bounds
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max R (2 * Real.exp M), fun w hw => ?_⟩
  by_contra hlt
  push Not at hlt
  have hRw : R ≤ ‖w‖ := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  have h2 : 2 * Real.exp M < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  have h1 := (hR w hRw).1
  have hw' : green c b w ≤ M := hw
  have : Real.log ‖w‖ ≤ M + Real.log 2 := by linarith
  have hpos : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) h2
  have : ‖w‖ ≤ 2 * Real.exp M := by
    rw [← Real.exp_log hpos, ← Real.exp_log (show (0:ℝ) < 2 by norm_num), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

lemma continuous_tantibar_iterate (c : ℂ) (n : ℕ) : Continuous ((Tantibar c)^[n]) :=
  ((Complex.continuous_conj.pow 2).add continuous_const).iterate n

lemma norm_tantibar_le (c w : ℂ) : ‖Tantibar c w‖ ≤ ‖w‖ ^ 2 + ‖c‖ := by
  unfold Tantibar
  calc ‖(conj w) ^ 2 + c‖ ≤ ‖(conj w) ^ 2‖ + ‖c‖ := norm_add_le _ _
    _ = ‖w‖ ^ 2 + ‖c‖ := by rw [norm_pow, Complex.norm_conj]

/-- The Green function is continuous on the whole plane. -/
theorem IsBoettcher.continuous_green (hb : IsBoettcher c b) : Continuous (green c b) := by
  rw [continuous_iff_continuousAt]
  intro w0
  by_cases h0 : Escapes c w0
  · have hopen := Submission.Obl.root_parabolic_basin_boettcher.isOpen_escapes c
    have hev : green c b =ᶠ[𝓝 w0] fun w => Real.log ‖b w‖ :=
      Filter.eventually_of_mem (hopen.mem_nhds h0) fun w hw => green_of_escapes hw
    refine ContinuousAt.congr ?_ hev.symm
    have hbc : ContinuousAt (fun w => b w) w0 :=
      (hb.analytic w0 (hb.mem_source h0)).continuousAt
    exact (hbc.norm).log (by linarith [hb.one_lt_norm h0])
  · -- at a point with bounded orbit, the Green function tends to `0`
    obtain ⟨M0, hM0⟩ : ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w0‖ ≤ M := by
      by_contra h; exact h0 h
    obtain ⟨R, hR, hRlog⟩ := hb.green_log_bounds
    set R1 : ℝ := max R (M0 + 1) with hR1
    have hR1R : R ≤ R1 := le_max_left _ _
    have hR1M : M0 + 1 ≤ R1 := le_max_right _ _
    have hR1pos : 0 < R1 := lt_of_lt_of_le (by linarith [norm_nonneg c]) hR1R
    rw [ContinuousAt, green_of_not_escapes h0, Metric.tendsto_nhds]
    intro ε hε
    set B : ℝ := Real.log (R1 ^ 2 + ‖c‖) + Real.log 2 with hB
    have hBpos : 0 ≤ B := by
      have : 1 ≤ R1 ^ 2 + ‖c‖ := by nlinarith [norm_nonneg c]
      have := Real.log_nonneg this
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
      linarith
    obtain ⟨N, hN⟩ : ∃ N : ℕ, B / 2 ^ N < ε := by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (B + 1) by positivity)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨N, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (1 / 2 : ℝ) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
      have h2 : B < ε * 2 ^ N := by
        have := (lt_div_iff₀ (by positivity : (0:ℝ) < B + 1)).mp hN
        nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) N]
      exact h2
    -- the first `N + 1` iterates stay below `R1` near `w0`
    have hnear' : ∀ᶠ w in 𝓝 w0, ∀ j ∈ {j : ℕ | j ≤ N}, ‖(Tantibar c)^[j] w‖ < R1 := by
      refine (Filter.eventually_all_finite (Set.finite_le_nat N)).mpr fun j _ => ?_
      have hc := (continuous_tantibar_iterate c j).continuousAt (x := w0)
      have : ‖(Tantibar c)^[j] w0‖ < R1 := by linarith [hM0 j]
      exact hc.norm.eventually (gt_mem_nhds this)
    have hnear : ∀ᶠ w in 𝓝 w0, ∀ j ≤ N, ‖(Tantibar c)^[j] w‖ < R1 := by
      filter_upwards [hnear'] with w hw j hj using hw j hj
    filter_upwards [hnear] with w hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb.green_nonneg w)]
    by_cases hesc : Escapes c w
    · have hex : ∃ m : ℕ, R1 < ‖(Tantibar c)^[m] w‖ := by
        by_contra hne
        push Not at hne
        exact hesc ⟨R1, hne⟩
      classical
      set m := Nat.find hex with hm
      have hmR : R1 < ‖(Tantibar c)^[m] w‖ := Nat.find_spec hex
      have hmN : N < m := by
        by_contra hle
        push Not at hle
        exact absurd (hw m hle) (not_lt.mpr hmR.le)
      have hprev : ‖(Tantibar c)^[m - 1] w‖ ≤ R1 := by
        have := Nat.find_min hex (show m - 1 < m by omega)
        push Not at this
        exact this
      have hupper : ‖(Tantibar c)^[m] w‖ ≤ R1 ^ 2 + ‖c‖ := by
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, iterate_succ_apply']
        calc ‖Tantibar c ((Tantibar c)^[m - 1] w)‖ ≤ ‖(Tantibar c)^[m - 1] w‖ ^ 2 + ‖c‖ :=
              norm_tantibar_le _ _
          _ ≤ R1 ^ 2 + ‖c‖ := by
              have := norm_nonneg ((Tantibar c)^[m - 1] w)
              nlinarith
      have hgm := (hRlog _ (hR1R.trans hmR.le)).2
      have hiter := hb.green_iterate m w
      have hpos : 0 < ‖(Tantibar c)^[m] w‖ := lt_trans hR1pos hmR
      have hlog : Real.log ‖(Tantibar c)^[m] w‖ ≤ Real.log (R1 ^ 2 + ‖c‖) :=
        Real.log_le_log hpos hupper
      have hgB : green c b ((Tantibar c)^[m] w) ≤ B := by linarith
      have h2m : (2 : ℝ) ^ N ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hmN.le
      have hgw : green c b w = green c b ((Tantibar c)^[m] w) / 2 ^ m := by
        rw [hiter]; field_simp
      rw [hgw]
      calc green c b ((Tantibar c)^[m] w) / 2 ^ m ≤ B / 2 ^ m :=
            div_le_div_of_nonneg_right hgB (by positivity)
        _ ≤ B / 2 ^ N := div_le_div_of_nonneg_left hBpos (by positivity) h2m
        _ < ε := hN
    · rw [green_of_not_escapes hesc]; exact hε

end Submission.Obl.basin_graph_saturation_local_equations
