import Mathlib

open Set Filter Topology

private lemma eventually_exists_nat_div_mem_Ioo
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (N : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, N ≤ n ∧ x / (n : ℝ) ∈ Ioo a b := by
  have hb : 0 < b := lt_trans ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hscale_pos : 0 < 2 * a * b / (b - a) := by positivity
  let M : ℝ := max (b * (N : ℝ)) (2 * a * b / (b - a))
  refine eventually_atTop.2 ⟨M, ?_⟩
  intro x hxM
  have hx_ge_bN : b * (N : ℝ) ≤ x := (le_max_left _ _).trans hxM
  have hx_ge_scale : 2 * a * b / (b - a) ≤ x := (le_max_right _ _).trans hxM
  have hx_pos : 0 < x := by linarith
  let n : ℕ := ⌊x / b⌋₊ + 1
  have hn_nat_pos : 0 < n := by
    dsimp [n]
    exact Nat.succ_pos _
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_nat_pos
  have hx_div_b_nonneg : 0 ≤ x / b := div_nonneg hx_pos.le hb.le
  have hN_floor : N ≤ ⌊x / b⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hb]
    nlinarith [hx_ge_bN]
  have hnN : N ≤ n := hN_floor.trans (Nat.le_succ _)
  have hxb_lt_n : x / b < (n : ℝ) := by
    simpa [n] using Nat.lt_floor_add_one (x / b)
  have hn_le_xb_add_one : (n : ℝ) ≤ x / b + 1 := by
    have hfloor_le : (⌊x / b⌋₊ : ℝ) ≤ x / b := Nat.floor_le hx_div_b_nonneg
    dsimp [n]
    norm_num
    linarith
  have hbase_lt_x : a * b / (b - a) < x := by
    have hbase_pos : 0 < a * b / (b - a) := by positivity
    have hbase_lt_scale : a * b / (b - a) < 2 * (a * b / (b - a)) := by
      nlinarith
    have hscale_eq : 2 * (a * b / (b - a)) = 2 * a * b / (b - a) := by ring
    rw [hscale_eq] at hbase_lt_scale
    exact hbase_lt_scale.trans_le hx_ge_scale
  have hmain : a * b < x * (b - a) := by
    exact (div_lt_iff₀ hba).mp hbase_lt_x
  have hxb_add_one_lt_xa : x / b + 1 < x / a := by
    field_simp [ha.ne', hb.ne']
    nlinarith
  have hn_lt_xa : (n : ℝ) < x / a :=
    hn_le_xb_add_one.trans_lt hxb_add_one_lt_xa
  have hlow : a < x / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]
    rw [lt_div_iff₀ ha] at hn_lt_xa
    nlinarith
  have hhigh : x / (n : ℝ) < b := by
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hb] at hxb_lt_n
    nlinarith
  exact ⟨n, hnN, hlow, hhigh⟩

/--
Suppose $f : \mathbb{R} \to \mathbb{R}$ is continuous and for every $\alpha > 0$, $\lim_{n \to \infty} f(n\alpha) = 0$. Prove that $\lim_{x \to \infty} f(x) = 0$.
-/
theorem putnam_1964_b3
(f : ℝ → ℝ)
(hf : Continuous f ∧ ∀ α > 0, Tendsto (fun n : ℕ ↦ f (n * α)) atTop (𝓝 0))
: (Tendsto f atTop (𝓝 0)) :=
by
  classical
  rcases hf with ⟨hf_cont, hf_seq⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 2
  have hη_pos : 0 < η := by positivity
  let X := {x : ℝ // x ∈ Ioo (1 : ℝ) 2}
  haveI : BaireSpace X := isOpen_Ioo.baireSpace
  haveI : Nonempty X := ⟨⟨(3 / 2 : ℝ), by norm_num⟩⟩
  let C : ℕ → Set X :=
    fun N => {a | ∀ n : ℕ, N ≤ n → |f ((n : ℝ) * (a : ℝ))| ≤ η}
  have hC_closed : ∀ N, IsClosed (C N) := by
    intro N
    have hclosed : IsClosed (⋂ n : ℕ,
        {a : X | N ≤ n → |f ((n : ℝ) * (a : ℝ))| ≤ η}) := by
      refine isClosed_iInter fun n : ℕ => ?_
      by_cases hn : N ≤ n
      · have hcont_n : Continuous fun a : X => |f ((n : ℝ) * (a : ℝ))| := by
          exact continuous_abs.comp (hf_cont.comp (continuous_const.mul continuous_subtype_val))
        simpa [hn] using isClosed_le hcont_n continuous_const
      · simp [hn]
    have hC_eq : C N = ⋂ n : ℕ,
        {a : X | N ≤ n → |f ((n : ℝ) * (a : ℝ))| ≤ η} := by
      ext a
      simp [C]
    rw [hC_eq]
    exact hclosed
  have hC_cover : (⋃ N, C N) = univ := by
    ext a
    constructor
    · intro _
      trivial
    · intro _
      have ha_pos : 0 < (a : ℝ) := lt_trans zero_lt_one a.property.1
      have h_eventually :
          ∀ᶠ n : ℕ in atTop, |f ((n : ℝ) * (a : ℝ))| ≤ η := by
        filter_upwards [(Metric.tendsto_nhds.mp (hf_seq (a : ℝ) ha_pos) η hη_pos)]
          with n hn
        simpa [Real.dist_eq, abs_sub_comm] using hn.le
      rcases eventually_atTop.mp h_eventually with ⟨N, hN⟩
      exact mem_iUnion.mpr ⟨N, by simpa [C] using hN⟩
  rcases nonempty_interior_of_iUnion_of_closed hC_closed hC_cover with ⟨N, a, ha_int⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha_int) with
    ⟨δ, hδ_pos, hδ_subset⟩
  let c : ℝ := a
  let r : ℝ := min (δ / 2) (min ((c - 1) / 2) ((2 - c) / 2))
  have hc_gt_one : 1 < c := a.property.1
  have hc_lt_two : c < 2 := a.property.2
  have hr_pos : 0 < r := by
    dsimp [r]
    apply lt_min
    · positivity
    · apply lt_min <;> linarith
  have hr_le_delta : r ≤ δ / 2 := by
    dsimp [r]
    exact min_le_left _ _
  have hr_le_left : r ≤ (c - 1) / 2 := by
    dsimp [r]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_right : r ≤ (2 - c) / 2 := by
    dsimp [r]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let lo : ℝ := c - r
  let hi : ℝ := c + r
  have hlo_pos : 0 < lo := by
    dsimp [lo]
    nlinarith
  have hlo_hi : lo < hi := by
    dsimp [lo, hi]
    linarith
  have h_uniform :
      ∀ α : ℝ, α ∈ Ioo lo hi →
        ∀ n : ℕ, N ≤ n → |f ((n : ℝ) * α)| ≤ η := by
    intro α hα n hn
    rcases hα with ⟨hloα, hαhi⟩
    dsimp [lo, hi] at hloα hαhi
    have hαX : α ∈ Ioo (1 : ℝ) 2 := by
      constructor
      · nlinarith
      · nlinarith
    let αX : X := ⟨α, hαX⟩
    have hα_ball : αX ∈ Metric.ball a δ := by
      have h_abs : |α - c| < δ := by
        have h_abs_r : |α - c| < r := by
          rw [abs_lt]
          constructor <;> linarith
        have hr_delta : r < δ := by nlinarith
        exact h_abs_r.trans hr_delta
      simpa [Metric.mem_ball, Real.dist_eq, c, αX]
    have hαC : αX ∈ C N := hδ_subset hα_ball
    exact hαC n hn
  filter_upwards [eventually_exists_nat_div_mem_Ioo hlo_pos hlo_hi N] with x hx
  rcases hx with ⟨n, hnN, hxn⟩
  have hn_ne : (n : ℝ) ≠ 0 := by
    intro hn
    have hdiv_zero : x / (n : ℝ) = 0 := by simp [hn]
    have hlo_lt_zero : lo < 0 := by simpa [hdiv_zero] using hxn.1
    linarith
  have hbound := h_uniform (x / (n : ℝ)) hxn n hnN
  have hx_eq : (n : ℝ) * (x / (n : ℝ)) = x := by
    field_simp [hn_ne]
  have hε_eta : η < ε := by
    dsimp [η]
    linarith
  have hlt : |f x| < ε := by
    calc
      |f x| = |f ((n : ℝ) * (x / (n : ℝ)))| := by rw [hx_eq]
      _ ≤ η := hbound
      _ < ε := hε_eta
  simpa [Real.dist_eq, abs_sub_comm] using hlt
