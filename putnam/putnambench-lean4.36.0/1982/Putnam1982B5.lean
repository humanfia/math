import Mathlib

open Set Function Filter Topology Polynomial Real

namespace Putnam1982B5

private lemma phi_strictMonoOn :
    StrictMonoOn (fun y : ℝ => y * Real.log y) (Ici (Real.exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) Real.continuous_mul_log.continuousOn ?_
  intro y hy
  rw [interior_Ici] at hy
  rw [Real.deriv_mul_log (ne_of_gt ((Real.exp_pos 1).trans hy))]
  have hlog : 1 < Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hy
  linarith

private lemma exp_mul_log_le_self_of_exp_le {y : ℝ} (hy : Real.exp 1 ≤ y) :
    Real.exp 1 * Real.log y ≤ y := by
  have hypos : 0 < y := (Real.exp_pos 1).trans_le hy
  calc
    Real.exp 1 * Real.log y ≤ Real.exp (Real.log y) := Real.exp_one_mul_le_exp
    _ = y := Real.exp_log hypos

private lemma log_pos_of_exp_le {y : ℝ} (hy : Real.exp 1 ≤ y) :
    0 < Real.log y := by
  have hlog : 1 ≤ Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hy
  linarith

end Putnam1982B5

/--
For all $x > e^e$, let $S = u_0, u_1, \dots$ be a recursively defined sequence with $u_0 = e$ and $u_{n+1} = \log_{u_n} x$ for all $n \ge 0$. Prove that $S_x$ converges to some real number $g(x)$ and that this function $g$ is continuous for $x > e^e$.
-/
theorem putnam_1982_b5
(T : Set ℝ)
(hT : T = Ioi (Real.exp (Real.exp 1)))
(S : ℝ → ℕ → ℝ)
(hS : ∀ x ∈ T, S x 0 = (Real.exp 1) ∧ ∀ n : ℕ, S x (n + 1) = Real.logb (S x n) x)
(g : ℝ → ℝ)
: ∀ x ∈ T, (∃ L : ℝ, Tendsto (S x) atTop (𝓝 L)) ∧
(∀ x ∈ T, Tendsto (S x) atTop (𝓝 (g x))) → ContinuousOn g T :=
by
  intro _x0 _hx0 hconv
  have hmono := Putnam1982B5.phi_strictMonoOn
  have hdata :
      ∀ x ∈ T,
        Real.exp 1 ≤ g x ∧ g x ≤ Real.log x ∧ g x * Real.log (g x) = Real.log x := by
    intro x hxT
    have hxIoi : x ∈ Ioi (Real.exp (Real.exp 1)) := by simpa [hT] using hxT
    have hxgt : Real.exp (Real.exp 1) < x := hxIoi
    have hlogx_gt : Real.exp 1 < Real.log x := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_lt_log (Real.exp_pos (Real.exp 1)) hxgt
    have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans hlogx_gt
    rcases hS x hxT with ⟨hS0, hSstep⟩
    have hbounds : ∀ n : ℕ, Real.exp 1 ≤ S x n ∧ S x n ≤ Real.log x := by
      intro n
      induction n with
      | zero =>
          constructor
          · simp [hS0]
          · rw [hS0]
            exact le_of_lt hlogx_gt
      | succ n ih =>
          have hlogSn_pos : 0 < Real.log (S x n) :=
            Putnam1982B5.log_pos_of_exp_le ih.1
          have hlogSn_ge_one : 1 ≤ Real.log (S x n) := by
            rw [← Real.log_exp 1]
            exact Real.log_le_log (Real.exp_pos 1) ih.1
          have hlogSn_le_loglogx :
              Real.log (S x n) ≤ Real.log (Real.log x) := by
            exact Real.log_le_log ((Real.exp_pos 1).trans_le ih.1) ih.2
          have hmul_le :
              Real.exp 1 * Real.log (S x n) ≤ Real.log x := by
            calc
              Real.exp 1 * Real.log (S x n)
                  ≤ Real.exp 1 * Real.log (Real.log x) :=
                    mul_le_mul_of_nonneg_left hlogSn_le_loglogx (le_of_lt (Real.exp_pos 1))
              _ ≤ Real.log x :=
                    Putnam1982B5.exp_mul_log_le_self_of_exp_le (le_of_lt hlogx_gt)
          have hupper_mul : Real.log x ≤ Real.log x * Real.log (S x n) := by
            calc
              Real.log x = Real.log x * 1 := by ring
              _ ≤ Real.log x * Real.log (S x n) :=
                    mul_le_mul_of_nonneg_left hlogSn_ge_one (le_of_lt hlogx_pos)
          constructor
          · rw [hSstep n, ← Real.log_div_log]
            exact (le_div_iff₀ hlogSn_pos).2 hmul_le
          · rw [hSstep n, ← Real.log_div_log]
            exact (div_le_iff₀ hlogSn_pos).2 hupper_mul
    have hlim : Tendsto (S x) atTop (𝓝 (g x)) := hconv.2 x hxT
    have hg_ge : Real.exp 1 ≤ g x := by
      exact isClosed_Ici.mem_of_tendsto hlim
        (Eventually.of_forall fun n => (hbounds n).1)
    have hg_le : g x ≤ Real.log x := by
      exact isClosed_Iic.mem_of_tendsto hlim
        (Eventually.of_forall fun n => (hbounds n).2)
    have hgpos : 0 < g x := (Real.exp_pos 1).trans_le hg_ge
    have hlogg_ne : Real.log (g x) ≠ 0 :=
      ne_of_gt (Putnam1982B5.log_pos_of_exp_le hg_ge)
    have hlim_shift : Tendsto (fun n : ℕ => S x (n + 1)) atTop (𝓝 (g x)) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hlim_step : Tendsto (fun n : ℕ => Real.logb (S x n) x) atTop (𝓝 (g x)) := by
      simpa [hSstep] using hlim_shift
    have hlim_logb :
        Tendsto (fun n : ℕ => Real.logb (S x n) x) atTop
          (𝓝 (Real.logb (g x) x)) := by
      have hbase :
          Tendsto (fun y : ℝ => Real.log x / Real.log y) (𝓝 (g x))
            (𝓝 (Real.log x / Real.log (g x))) :=
        tendsto_const_nhds.div ((Real.continuousAt_log (ne_of_gt hgpos)).tendsto) hlogg_ne
      simpa [Real.logb, Function.comp_def] using hbase.comp hlim
    have hfixed_logb : g x = Real.logb (g x) x :=
      tendsto_nhds_unique hlim_step hlim_logb
    have hfixed : g x * Real.log (g x) = Real.log x := by
      have hdiv : g x = Real.log x / Real.log (g x) := by
        simpa [Real.logb] using hfixed_logb
      calc
        g x * Real.log (g x) = (Real.log x / Real.log (g x)) * Real.log (g x) := by
          exact congrArg (fun z => z * Real.log (g x)) hdiv
        _ = Real.log x := by
          exact div_mul_cancel₀ (Real.log x) hlogg_ne
    exact ⟨hg_ge, hg_le, hfixed⟩
  intro x hxT
  have hxIoi : x ∈ Ioi (Real.exp (Real.exp 1)) := by simpa [hT] using hxT
  have hxpos : 0 < x := (Real.exp_pos (Real.exp 1)).trans hxIoi
  have hlog_tendsto :
      Tendsto Real.log (𝓝[T] x) (𝓝 (Real.log x)) :=
    (Real.continuousAt_log (ne_of_gt hxpos)).tendsto.mono_left nhdsWithin_le_nhds
  have hg_ge : Real.exp 1 ≤ g x := (hdata x hxT).1
  have hfixed_x : g x * Real.log (g x) = Real.log x := (hdata x hxT).2.2
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    by_cases hae : a < Real.exp 1
    · filter_upwards [self_mem_nhdsWithin] with y hyT
      exact hae.trans_le (hdata y hyT).1
    · have ha_mem : a ∈ Ici (Real.exp 1) := le_of_not_gt hae
      have hphi_lt : a * Real.log a < Real.log x := by
        have : a * Real.log a < g x * Real.log (g x) :=
          hmono ha_mem hg_ge ha
        simpa [hfixed_x] using this
      have hevent : ∀ᶠ y in 𝓝[T] x, a * Real.log a < Real.log y :=
        hlog_tendsto.eventually_const_lt hphi_lt
      filter_upwards [self_mem_nhdsWithin, hevent] with y hyT hylog
      have hgy_mem : g y ∈ Ici (Real.exp 1) := (hdata y hyT).1
      have hphi_gy : g y * Real.log (g y) = Real.log y := (hdata y hyT).2.2
      exact (hmono.lt_iff_lt ha_mem hgy_mem).1 (by simpa [hphi_gy] using hylog)
  · intro b hb
    have hb_mem : b ∈ Ici (Real.exp 1) := le_trans hg_ge (le_of_lt hb)
    have hphi_gt : Real.log x < b * Real.log b := by
      have : g x * Real.log (g x) < b * Real.log b :=
        hmono hg_ge hb_mem hb
      simpa [hfixed_x] using this
    have hevent : ∀ᶠ y in 𝓝[T] x, Real.log y < b * Real.log b :=
      hlog_tendsto.eventually_lt_const hphi_gt
    filter_upwards [self_mem_nhdsWithin, hevent] with y hyT hylog
    have hgy_mem : g y ∈ Ici (Real.exp 1) := (hdata y hyT).1
    have hphi_gy : g y * Real.log (g y) = Real.log y := (hdata y hyT).2.2
    exact (hmono.lt_iff_lt hgy_mem hb_mem).1 (by simpa [hphi_gy] using hylog)
