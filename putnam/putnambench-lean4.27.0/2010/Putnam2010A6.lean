import Mathlib

open Filter Topology Set MeasureTheory

namespace Putnam2010A6

private lemma one_sub_prod_le_sum_one_sub
    (s : Finset ℕ) (r : ℕ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ r i) (h1 : ∀ i ∈ s, r i ≤ 1) :
    1 - ∏ i ∈ s, r i ≤ ∑ i ∈ s, (1 - r i) := by
  classical
  revert h0 h1
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro a s has ih h0' h1'
    have h0s : ∀ i ∈ s, 0 ≤ r i := fun i hi => h0' i (by simp [hi])
    have h1s : ∀ i ∈ s, r i ≤ 1 := fun i hi => h1' i (by simp [hi])
    have ihs := ih h0s h1s
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, r i := Finset.prod_nonneg h0s
    have hprod_le_one : ∏ i ∈ s, r i ≤ (1 : ℝ) := by
      simpa using
        (Finset.prod_le_prod h0s (fun i hi => h1s i hi) :
          ∏ i ∈ s, r i ≤ ∏ _i ∈ s, (1 : ℝ))
    have ha0 : 0 ≤ r a := h0' a (by simp [has])
    have ha1 : r a ≤ 1 := h1' a (by simp [has])
    have hone_sub_nonneg : 0 ≤ 1 - r a := sub_nonneg.mpr ha1
    have hmul : (∏ i ∈ s, r i) * (1 - r a) ≤ 1 * (1 - r a) :=
      mul_le_mul_of_nonneg_right hprod_le_one hone_sub_nonneg
    calc
      1 - ∏ i ∈ insert a s, r i
          = (1 - ∏ i ∈ s, r i) + (∏ i ∈ s, r i) * (1 - r a) := by
              rw [Finset.prod_insert has]
              ring
      _ ≤ (∑ i ∈ s, (1 - r i)) + (1 - r a) := by nlinarith
      _ = ∑ i ∈ insert a s, (1 - r i) := by
              rw [Finset.sum_insert has]
              ring

private lemma prod_Ico_ratio_eq
    (a : ℕ → ℝ) (hpos : ∀ n, a n ≠ 0) {m n : ℕ} (hmn : m ≤ n) :
    (∏ i ∈ Finset.Ico m n, a (i + 1) / a i) = a n / a m := by
  let u : ℕ → ℝˣ := fun n => Units.mk0 (a n) (hpos n)
  have hu := Finset.prod_Ico_div u hmn
  have hval := congrArg (fun q : ℝˣ => (q : ℝ)) hu
  simpa [u] using hval

private lemma not_summable_one_sub_ratio
    {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (hstep : ∀ n, a (n + 1) ≤ a n)
    (hlim : Tendsto a atTop (𝓝 0)) :
    ¬ Summable (fun n => 1 - a (n + 1) / a n) := by
  intro hsum
  have hnonneg : ∀ n, 0 ≤ 1 - a (n + 1) / a n := by
    intro n
    exact sub_nonneg.mpr ((div_le_one (hpos n)).2 (hstep n))
  rcases (summable_iff_vanishing_norm.mp hsum) (1 / 2 : ℝ) (by norm_num) with ⟨s, hs⟩
  rcases Finset.exists_nat_subset_range s with ⟨N, hNs⟩
  have hNpos : 0 < a N := hpos N
  have hsmall_event : ∀ᶠ n in atTop, a n < a N / 2 :=
    (tendsto_order.mp hlim).2 (a N / 2) (by positivity)
  rcases eventually_atTop.mp hsmall_event with ⟨M₀, hM₀⟩
  let M := max N M₀
  have hNM : N ≤ M := le_max_left N M₀
  have hM₀M : M₀ ≤ M := le_max_right N M₀
  have hsmall : a M < a N / 2 := hM₀ M hM₀M
  have hdisj : Disjoint (Finset.Ico N M) s := by
    rw [Finset.disjoint_left]
    intro i hiI his
    have hi_lt_N : i < N := Finset.mem_range.mp (hNs his)
    have hi_ge_N : N ≤ i := (Finset.mem_Ico.mp hiI).1
    exact not_lt_of_ge hi_ge_N hi_lt_N
  have hprod_le :
      (∏ i ∈ Finset.Ico N M, a (i + 1) / a i) ≤ (1 / 2 : ℝ) := by
    rw [prod_Ico_ratio_eq a (fun n => (hpos n).ne') hNM]
    rw [div_le_iff₀ hNpos]
    nlinarith
  have htail_lower :
      (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.Ico N M, (1 - a (i + 1) / a i) := by
    have hfinite :=
      one_sub_prod_le_sum_one_sub (Finset.Ico N M) (fun i => a (i + 1) / a i)
        (fun i _ => div_nonneg (le_of_lt (hpos (i + 1))) (le_of_lt (hpos i)))
        (fun i _ => (div_le_one (hpos i)).2 (hstep i))
    have hhalf : (1 / 2 : ℝ) ≤
        1 - ∏ i ∈ Finset.Ico N M, a (i + 1) / a i := by
      linarith
    exact hhalf.trans hfinite
  have htail_upper :
      ∑ i ∈ Finset.Ico N M, (1 - a (i + 1) / a i) < (1 / 2 : ℝ) := by
    have htail_nonneg :
        0 ≤ ∑ i ∈ Finset.Ico N M, (1 - a (i + 1) / a i) :=
      Finset.sum_nonneg fun i _ => hnonneg i
    have hnorm := hs (Finset.Ico N M) hdisj
    rw [Real.norm_eq_abs, abs_of_nonneg htail_nonneg] at hnorm
    exact hnorm
  linarith

private lemma tendsto_sum_one_sub_ratio_atTop
    {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (hstep : ∀ n, a (n + 1) ≤ a n)
    (hlim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (1 - a (i + 1) / a i)) atTop atTop := by
  have hnonneg : ∀ n, 0 ≤ 1 - a (n + 1) / a n := by
    intro n
    exact sub_nonneg.mpr ((div_le_one (hpos n)).2 (hstep n))
  by_contra hnot
  exact not_summable_one_sub_ratio hpos hstep hlim
    ((summable_iff_not_tendsto_nat_atTop_of_nonneg hnonneg).mpr hnot)

private lemma half_step_uIcc_subset_nonneg (k : ℕ) :
    uIcc ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2) ⊆ Ici (0 : ℝ) := by
  intro x hx
  have hle_int : (k : ℝ) / 2 ≤ (((k + 1 : ℕ) : ℝ) / 2) := by
    norm_num [Nat.cast_add]
    linarith
  have hx' : x ∈ Icc ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2) := by
    rw [Set.uIcc_of_le hle_int] at hx
    exact hx
  simp
  linarith [hx'.1, show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]

end Putnam2010A6

-- Note: uses (ℝ → ℝ) instead of (Ici 0 → ℝ)
/--
Let $f:[0,\infty)\to \mathbb{R}$ be a strictly decreasing continuous function
such that $\lim_{x\to\infty} f(x) = 0$. Prove that
$\int_0^\infty \frac{f(x)-f(x+1)}{f(x)}\,dx$ diverges.
-/
theorem putnam_2010_a6
(f : ℝ → ℝ)
(hf : (StrictAntiOn f (Ici 0) ∧ ContinuousOn f (Ici 0) ∧ Tendsto f atTop (𝓝 0)))
: ¬∃ y : ℝ, Tendsto (fun z : ℝ => ∫ x in Ico 0 z, ((f x) - f (x + 1))/(f x)) atTop (𝓝 y) :=
by
  rcases hf with ⟨hfanti, hfcont, hflim⟩
  let g : ℝ → ℝ := fun x => (f x - f (x + 1)) / f x
  have hf_pos : ∀ {x : ℝ}, 0 ≤ x → 0 < f x := by
    intro x hx
    by_contra hnot
    have hxle : f x ≤ 0 := le_of_not_gt hnot
    have hxc_mem : x + 1 ∈ Ici (0 : ℝ) := by
      simp
      linarith
    have hx_mem : x ∈ Ici (0 : ℝ) := by simpa using hx
    have hlt : f (x + 1) < f x := hfanti hx_mem hxc_mem (by linarith)
    have hneg : f (x + 1) < 0 := lt_of_lt_of_le hlt hxle
    have hev : ∀ᶠ y in atTop, f y ≤ f (x + 1) := by
      refine eventually_atTop.mpr ⟨x + 1, ?_⟩
      intro y hy
      exact hfanti.antitoneOn hxc_mem (by simp [show 0 ≤ y by linarith]) hy
    have hlim_le : (0 : ℝ) ≤ f (x + 1) := le_of_tendsto hflim hev
    linarith
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hshift : ContinuousOn (fun x : ℝ => f (x + 1)) (Ici 0) := by
      have hmap : MapsTo (fun x : ℝ => x + 1) (Ici 0) (Ici 0) := by
        intro x hx
        simp at hx ⊢
        linarith
      simpa [Function.comp_def] using
        hfcont.comp ((continuous_id.add continuous_const).continuousOn) hmap
    exact (hfcont.sub hshift).div hfcont (fun x hx => (hf_pos (by simpa using hx)).ne')
  let a : ℕ → ℝ := fun n => f (((n : ℝ) + 1) / 2)
  have ha_pos : ∀ n, 0 < a n := by
    intro n
    exact hf_pos (by positivity)
  have ha_step : ∀ n, a (n + 1) ≤ a n := by
    intro n
    have hle : ((n : ℝ) + 1) / 2 ≤ (((n + 1 : ℕ) : ℝ) + 1) / 2 := by
      norm_num [Nat.cast_add]
      linarith
    exact hfanti.antitoneOn (by simp; positivity) (by simp; positivity) hle
  have ha_arg_tendsto : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 2) atTop atTop := by
    exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have ha_lim : Tendsto a atTop (𝓝 0) := hflim.comp ha_arg_tendsto
  have hsum_atTop :
      Tendsto (fun n => ∑ i ∈ Finset.range n, (1 - a (i + 1) / a i)) atTop atTop :=
    Putnam2010A6.tendsto_sum_one_sub_ratio_atTop ha_pos ha_step ha_lim
  have hhalf_sum_atTop :
      Tendsto (fun n => (1 / 2 : ℝ) *
        ∑ i ∈ Finset.range n, (1 - a (i + 1) / a i)) atTop atTop :=
    Filter.Tendsto.congr (fun n => by ring)
      (Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) hsum_atTop)
  have hseq_lower : ∀ n : ℕ,
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (1 - a (i + 1) / a i) ≤
        ∫ x in (0 : ℝ)..((n : ℝ) / 2), g x := by
    intro n
    have hsum_intervals :
        ∑ k ∈ Finset.range n, ∫ x in ((k : ℝ) / 2)..(((k + 1 : ℕ) : ℝ) / 2), g x
          = ∫ x in (0 : ℝ)..((n : ℝ) / 2), g x := by
      simpa using
        (intervalIntegral.sum_integral_adjacent_intervals
          (f := g) (μ := volume) (a := fun k : ℕ => (k : ℝ) / 2) (n := n)
          (fun k _ => by
            exact (hg_cont.mono
              (Putnam2010A6.half_step_uIcc_subset_nonneg k)).intervalIntegrable))
    calc
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (1 - a (i + 1) / a i)
          = ∑ k ∈ Finset.range n, (1 / 2 : ℝ) * (1 - a (k + 1) / a k) := by
              rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range n,
            ∫ x in ((k : ℝ) / 2)..(((k + 1 : ℕ) : ℝ) / 2), g x := by
          refine Finset.sum_le_sum ?_
          intro k hk
          have hkg :
              ∀ x ∈ Icc ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2),
                (1 - a (k + 1) / a k) ≤ g x := by
            intro x hx
            have hx_nonneg : 0 ≤ x := by
              linarith [hx.1, show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
            have hx_den_pos : 0 < f x := hf_pos hx_nonneg
            have hx_right_mem : x + 1 ∈ Ici (0 : ℝ) := by
              simp
              linarith
            have hnum_le : f (x + 1) ≤ f (((k : ℝ) + 2) / 2) := by
              have hbase : ((k : ℝ) + 2) / 2 ≤ x + 1 := by
                linarith [hx.1]
              exact hfanti.antitoneOn (by simp; positivity) hx_right_mem hbase
            have hden_ge : f (((k : ℝ) + 1) / 2) ≤ f x := by
              have htop : x ≤ ((k : ℝ) + 1) / 2 := by
                simpa using hx.2
              exact hfanti.antitoneOn (by simpa using hx_nonneg) (by simp; positivity) htop
            have hratio :
                f (x + 1) / f x ≤ f (((k : ℝ) + 2) / 2) / f (((k : ℝ) + 1) / 2) := by
              exact div_le_div₀ (le_of_lt (hf_pos (by positivity)))
                hnum_le (hf_pos (by positivity)) hden_ge
            have hg_eq : g x = 1 - f (x + 1) / f x := by
              dsimp [g]
              field_simp [hx_den_pos.ne']
            have ha_k : a k = f (((k : ℝ) + 1) / 2) := by simp [a]
            have ha_k1 : a (k + 1) = f (((k : ℝ) + 2) / 2) := by
              norm_num [a, Nat.cast_add, add_assoc]
            rw [hg_eq, ha_k, ha_k1]
            exact sub_le_sub_left hratio 1
          have hconst_int :
              IntervalIntegrable (fun _ : ℝ => (1 - a (k + 1) / a k)) volume
                ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2) :=
            continuous_const.intervalIntegrable _ _
          have hg_int :
              IntervalIntegrable g volume ((k : ℝ) / 2) (((k + 1 : ℕ) : ℝ) / 2) := by
            exact (hg_cont.mono
              (Putnam2010A6.half_step_uIcc_subset_nonneg k)).intervalIntegrable
          have hmono :=
            intervalIntegral.integral_mono_on
              (by
                norm_num [Nat.cast_add]
                linarith : (k : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) / 2)
              hconst_int hg_int hkg
          have hconst_eval :
              ∫ _x in ((k : ℝ) / 2)..(((k + 1 : ℕ) : ℝ) / 2),
                  (1 - a (k + 1) / a k)
                = (1 / 2 : ℝ) * (1 - a (k + 1) / a k) := by
            rw [intervalIntegral.integral_const]
            have hlen :
                (((k + 1 : ℕ) : ℝ) / 2 - (k : ℝ) / 2) = (1 / 2 : ℝ) := by
              norm_num [Nat.cast_add]
              ring_nf
            rw [hlen]
            rfl
          exact hconst_eval ▸ hmono
      _ = ∫ x in (0 : ℝ)..((n : ℝ) / 2), g x := hsum_intervals
  have hseq_interval_atTop :
      Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..((n : ℝ) / 2), g x) atTop atTop :=
    tendsto_atTop_mono hseq_lower hhalf_sum_atTop
  intro hy
  rcases hy with ⟨y, hy⟩
  have hhalf_arg_atTop : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hy_seq :
      Tendsto (fun n : ℕ => ∫ x in Ico 0 ((n : ℝ) / 2), g x) atTop (𝓝 y) :=
    hy.comp hhalf_arg_atTop
  have hy_interval :
      Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..((n : ℝ) / 2), g x) atTop (𝓝 y) := by
    refine Filter.Tendsto.congr' ?_ hy_seq
    exact Filter.Eventually.of_forall fun n => by
      have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      dsimp [g]
      rw [intervalIntegral.integral_of_le hn]
      exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc
  exact (not_tendsto_nhds_of_tendsto_atTop hseq_interval_atTop y) hy_interval
