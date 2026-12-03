import Mathlib

open Filter Topology Set MeasureTheory
open scoped Interval

abbrev putnam_2008_a4_solution : Prop := False
-- False

private lemma putnam_2008_a4_one_le_exp_one : (1 : ℝ) ≤ Real.exp 1 :=
  Real.one_le_exp_iff.mpr zero_le_one

private lemma putnam_2008_a4_one_lt_exp_one : (1 : ℝ) < Real.exp 1 := by
  rw [Real.one_lt_exp_iff]
  norm_num

private lemma putnam_2008_a4_log_ceil_lt {x : ℝ} (hx : Real.exp 1 < x) :
    Nat.ceil (Real.log x) < Nat.ceil x := by
  have hxpos : 0 < x := (Real.exp_pos 1).trans hx
  have hxone : 1 ≤ x := by
    exact putnam_2008_a4_one_le_exp_one.trans hx.le
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hxone
  have hceil_log : (Nat.ceil (Real.log x) : ℝ) < Real.log x + 1 :=
    Nat.ceil_lt_add_one hlog_nonneg
  have hlog_add_le : Real.log x + 1 ≤ x := by
    linarith [Real.log_le_sub_one_of_pos hxpos]
  have hx_le_ceil : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  exact Nat.cast_lt.mp (hceil_log.trans_le (hlog_add_le.trans hx_le_ceil))

private lemma putnam_2008_a4_f_one {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x)) :
    f 1 = 1 := by
  rw [hf]
  simp

private lemma putnam_2008_a4_f_pos {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x)) :
    ∀ x : ℝ, 0 < x → 0 < f x := by
  have hmain : ∀ n : ℕ, ∀ x : ℝ, Nat.ceil x ≤ n → 0 < x → 0 < f x := by
    intro n
    induction n with
    | zero =>
        intro x hxceil hx
        have hceil0 : Nat.ceil x = 0 := Nat.eq_zero_of_le_zero hxceil
        have hxle : x ≤ 0 := Nat.ceil_eq_zero.mp hceil0
        linarith
    | succ n ih =>
        intro x hxceil hx
        by_cases hxe : x ≤ Real.exp 1
        · have hfx : f x = x := by
            simpa [hxe] using (congrFun hf x)
          simpa [hfx] using hx
        · have hxgt : Real.exp 1 < x := lt_of_not_ge hxe
          have hlog_pos : 0 < Real.log x := by
            apply Real.log_pos
            exact putnam_2008_a4_one_lt_exp_one.trans hxgt
          have hceil_log_le : Nat.ceil (Real.log x) ≤ n := by
            have hlt := putnam_2008_a4_log_ceil_lt hxgt
            omega
          have hlog_f_pos : 0 < f (Real.log x) := ih (Real.log x) hceil_log_le hlog_pos
          have hfx : f x = x * f (Real.log x) := by
            simpa [hxe] using (congrFun hf x)
          rw [hfx]
          exact mul_pos hx hlog_f_pos
  intro x hx
  exact hmain (Nat.ceil x) x le_rfl hx

private lemma putnam_2008_a4_f_mono_on_Ici_one {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x)) :
    MonotoneOn f (Ici (1 : ℝ)) := by
  have hpos := putnam_2008_a4_f_pos hf
  have hf_one := putnam_2008_a4_f_one hf
  have hmain :
      ∀ n : ℕ, ∀ y : ℝ, Nat.ceil y ≤ n → 1 ≤ y →
        ∀ x : ℝ, 1 ≤ x → x ≤ y → f x ≤ f y := by
    intro n
    induction n with
    | zero =>
        intro y hyceil hy
        have hceil0 : Nat.ceil y = 0 := Nat.eq_zero_of_le_zero hyceil
        have hyle : y ≤ 0 := Nat.ceil_eq_zero.mp hceil0
        linarith
    | succ n ih =>
        intro y hyceil hy x hx hxy
        by_cases hye : y ≤ Real.exp 1
        · have hxe : x ≤ Real.exp 1 := hxy.trans hye
          have hfx : f x = x := by
            simpa [hxe] using (congrFun hf x)
          have hfy : f y = y := by
            simpa [hye] using (congrFun hf y)
          simpa [hfx, hfy] using hxy
        · have hygt : Real.exp 1 < y := lt_of_not_ge hye
          have hypos : 0 < y := (zero_lt_one.trans_le hy)
          have hlogy_pos : 0 < Real.log y := by
            apply Real.log_pos
            exact putnam_2008_a4_one_lt_exp_one.trans hygt
          have hlogy_ge_one : 1 ≤ Real.log y := by
            rw [← Real.log_exp 1]
            exact Real.log_le_log (Real.exp_pos 1) hygt.le
          have hceil_logy_le : Nat.ceil (Real.log y) ≤ n := by
            have hlt := putnam_2008_a4_log_ceil_lt hygt
            omega
          have hfy : f y = y * f (Real.log y) := by
            simpa [hye] using (congrFun hf y)
          by_cases hxe : x ≤ Real.exp 1
          · have hfx : f x = x := by
              simpa [hxe] using (congrFun hf x)
            have hone_le_flogy : 1 ≤ f (Real.log y) := by
              have hmono_log := ih (Real.log y) hceil_logy_le hlogy_ge_one 1 le_rfl hlogy_ge_one
              simpa [hf_one] using hmono_log
            have hy_le_fy : y ≤ f y := by
              rw [hfy]
              calc
                y = y * 1 := by ring
                _ ≤ y * f (Real.log y) := mul_le_mul_of_nonneg_left hone_le_flogy hypos.le
            calc
              f x = x := hfx
              _ ≤ y := hxy
              _ ≤ f y := hy_le_fy
          · have hxgt : Real.exp 1 < x := lt_of_not_ge hxe
            have hxpos : 0 < x := (zero_lt_one.trans_le hx)
            have hlogx_pos : 0 < Real.log x := by
              apply Real.log_pos
              exact putnam_2008_a4_one_lt_exp_one.trans hxgt
            have hlogx_ge_one : 1 ≤ Real.log x := by
              rw [← Real.log_exp 1]
              exact Real.log_le_log (Real.exp_pos 1) hxgt.le
            have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy
            have hlog_mono :
                f (Real.log x) ≤ f (Real.log y) :=
              ih (Real.log y) hceil_logy_le hlogy_ge_one (Real.log x) hlogx_ge_one hlogxy
            have hfx : f x = x * f (Real.log x) := by
              simpa [hxe] using (congrFun hf x)
            rw [hfx, hfy]
            exact mul_le_mul hxy hlog_mono (le_of_lt (hpos (Real.log x) hlogx_pos)) hypos.le
  intro x hx y hy hxy
  exact hmain (Nat.ceil y) y le_rfl hy x hx hxy

private lemma putnam_2008_a4_exp_mul_inv {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x))
    {x : ℝ} (hx : 1 < x) :
    Real.exp x * (1 / f (Real.exp x)) = 1 / f x := by
  have hpos := putnam_2008_a4_f_pos hf
  have hbranch : ¬ Real.exp x ≤ Real.exp 1 := by
    rw [Real.exp_le_exp]
    exact not_le.mpr hx
  have hfe : f (Real.exp x) = Real.exp x * f x := by
    simpa [hbranch, Real.log_exp] using (congrFun hf (Real.exp x))
  have hfx_ne : f x ≠ 0 := ne_of_gt (hpos x (zero_lt_one.trans hx))
  rw [hfe]
  field_simp [Real.exp_ne_zero x, hfx_ne]

private lemma putnam_2008_a4_inv_antitone_on_Ici_one {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x)) :
    AntitoneOn (fun x : ℝ => 1 / f x) (Ici (1 : ℝ)) := by
  have hpos := putnam_2008_a4_f_pos hf
  have hmono := putnam_2008_a4_f_mono_on_Ici_one hf
  intro x hx y hy hxy
  exact one_div_le_one_div_of_le (hpos x (zero_lt_one.trans_le hx)) (hmono hx hy hxy)

private lemma putnam_2008_a4_base_integral {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x)) :
    (∫ x in (1 : ℝ)..Real.exp 1, 1 / f x) = 1 := by
  have hone_exp : (1 : ℝ) ≤ Real.exp 1 := putnam_2008_a4_one_le_exp_one
  have hcongr : EqOn (fun x : ℝ => 1 / f x) (fun x : ℝ => 1 / x) [[(1 : ℝ), Real.exp 1]] := by
    intro x hx
    have hxIcc : x ∈ Icc (1 : ℝ) (Real.exp 1) := by
      simpa [Set.uIcc_of_le hone_exp] using hx
    have hfx : f x = x := by
      simpa [hxIcc.2] using (congrFun hf x)
    simp [hfx]
  rw [intervalIntegral.integral_congr hcongr]
  rw [integral_one_div_of_pos zero_lt_one (Real.exp_pos 1)]
  simp [Real.log_exp]

private lemma putnam_2008_a4_exp_integral {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x))
    {b : ℝ} (hb : 1 ≤ b) :
    (∫ x in Real.exp 1..Real.exp b, 1 / f x) = ∫ x in (1 : ℝ)..b, 1 / f x := by
  let g : ℝ → ℝ := fun x => 1 / f x
  have hmono_exp : MonotoneOn Real.exp (Ioc (1 : ℝ) b) :=
    Real.exp_strictMono.monotone.monotoneOn _
  have hderiv :
      ∀ x ∈ Ioc (1 : ℝ) b,
        HasDerivWithinAt Real.exp (Real.exp x) (Ioc (1 : ℝ) b) x := by
    intro x hx
    exact (Real.hasDerivAt_exp x).hasDerivWithinAt
  have himage : Real.exp '' Ioc (1 : ℝ) b = Ioc (Real.exp 1) (Real.exp b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.exp_lt_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩
    · intro hy
      have hypos : 0 < y := (Real.exp_pos 1).trans hy.1
      refine ⟨Real.log y, ?_, Real.exp_log hypos⟩
      constructor
      · rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hy.1
      · rw [← Real.log_exp b]
        exact Real.log_le_log hypos hy.2
  have hjac :=
    MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      (s := Ioc (1 : ℝ) b) (f := Real.exp) (f' := Real.exp)
      measurableSet_Ioc hderiv hmono_exp g
  have hright :
      (∫ x in Ioc (1 : ℝ) b, Real.exp x • g (Real.exp x)) =
        ∫ x in Ioc (1 : ℝ) b, g x := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro x hx
    simpa [g, smul_eq_mul] using putnam_2008_a4_exp_mul_inv hf hx.1
  have hset : (∫ x in Ioc (Real.exp 1) (Real.exp b), g x) =
      ∫ x in Ioc (1 : ℝ) b, g x := by
    rw [← himage, hjac, hright]
  rw [intervalIntegral.integral_of_le (Real.exp_le_exp.mpr hb),
    intervalIntegral.integral_of_le hb]
  exact hset

private noncomputable def putnam_2008_a4_tower : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.exp (putnam_2008_a4_tower n)

private lemma putnam_2008_a4_tower_ge_one :
    ∀ n : ℕ, 1 ≤ putnam_2008_a4_tower n := by
  intro n
  induction n with
  | zero =>
      simp [putnam_2008_a4_tower]
  | succ n ih =>
      simp [putnam_2008_a4_tower, Real.one_le_exp_iff.mpr (zero_le_one.trans ih)]

private lemma putnam_2008_a4_integral_tower {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x)) :
    ∀ n : ℕ, (∫ x in (1 : ℝ)..putnam_2008_a4_tower n, 1 / f x) = n := by
  let g : ℝ → ℝ := fun x => 1 / f x
  have hant := putnam_2008_a4_inv_antitone_on_Ici_one hf
  have hone_exp : (1 : ℝ) ≤ Real.exp 1 := putnam_2008_a4_one_le_exp_one
  have hbase_int : IntervalIntegrable g volume (1 : ℝ) (Real.exp 1) := by
    refine (hant.mono ?_).intervalIntegrable
    intro x hx
    have hxIcc : x ∈ Icc (1 : ℝ) (Real.exp 1) := by
      simpa [Set.uIcc_of_le hone_exp] using hx
    exact hxIcc.1
  intro n
  induction n with
  | zero =>
      simp [putnam_2008_a4_tower]
  | succ n ih =>
      have hb : 1 ≤ putnam_2008_a4_tower n := putnam_2008_a4_tower_ge_one n
      have hle_exp : Real.exp 1 ≤ Real.exp (putnam_2008_a4_tower n) :=
        Real.exp_le_exp.mpr hb
      have htail_int : IntervalIntegrable g volume (Real.exp 1)
          (Real.exp (putnam_2008_a4_tower n)) := by
        refine (hant.mono ?_).intervalIntegrable
        intro x hx
        have hxIcc : x ∈ Icc (Real.exp 1) (Real.exp (putnam_2008_a4_tower n)) := by
          simpa [Set.uIcc_of_le hle_exp] using hx
        exact hone_exp.trans hxIcc.1
      have hadd := intervalIntegral.integral_add_adjacent_intervals hbase_int htail_int
      have hbase := putnam_2008_a4_base_integral hf
      have hrec := putnam_2008_a4_exp_integral hf hb
      change (∫ x in (1 : ℝ)..Real.exp (putnam_2008_a4_tower n), 1 / f x) = (n + 1 : ℕ)
      calc
        (∫ x in (1 : ℝ)..Real.exp (putnam_2008_a4_tower n), 1 / f x)
            = (∫ x in (1 : ℝ)..Real.exp 1, 1 / f x) +
                ∫ x in Real.exp 1..Real.exp (putnam_2008_a4_tower n), 1 / f x := by
              simpa [g] using hadd.symm
        _ = 1 + ∫ x in (1 : ℝ)..putnam_2008_a4_tower n, 1 / f x := by
              rw [hbase, hrec]
        _ = 1 + (n : ℝ) := by rw [ih]
        _ = (n + 1 : ℕ) := by norm_num [Nat.cast_add, Nat.cast_one, add_comm]

private lemma putnam_2008_a4_partial_mono {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x)) :
    Monotone (fun N : ℕ => ∑ n ∈ Finset.range N, 1 / f (n + 1)) := by
  have hpos := putnam_2008_a4_f_pos hf
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / f (n + 1) := by
    intro n
    have hnpos : (0 : ℝ) < n + 1 := by positivity
    exact div_nonneg zero_le_one (le_of_lt (hpos (n + 1) hnpos))
  intro M N hMN
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro n hn
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hn).trans_le hMN)
  · intro n hnN hnM
    exact hterm_nonneg n

private lemma putnam_2008_a4_partial_ge_tower {f : ℝ → ℝ}
    (hf : f = fun x => if x ≤ Real.exp 1 then x else x * f (Real.log x))
    (m : ℕ) :
    ∃ N : ℕ, (m : ℝ) ≤ ∑ n ∈ Finset.range N, 1 / f (n + 1) := by
  let g : ℝ → ℝ := fun x => 1 / f x
  let N : ℕ := Nat.ceil (putnam_2008_a4_tower m)
  have hpos := putnam_2008_a4_f_pos hf
  have hant := putnam_2008_a4_inv_antitone_on_Ici_one hf
  have hNtower : putnam_2008_a4_tower m ≤ (N : ℝ) := by
    simpa [N] using Nat.le_ceil (putnam_2008_a4_tower m)
  have hNupper : putnam_2008_a4_tower m ≤ (1 : ℝ) + N := by
    linarith
  have htower_ge : 1 ≤ putnam_2008_a4_tower m := putnam_2008_a4_tower_ge_one m
  have hupper_ge : (1 : ℝ) ≤ 1 + (N : ℝ) := by
    have hNnonneg : (0 : ℝ) ≤ N := by exact_mod_cast Nat.zero_le N
    linarith
  have hlarge_int : IntervalIntegrable g volume (1 : ℝ) (1 + (N : ℝ)) := by
    refine (hant.mono ?_).intervalIntegrable
    intro x hx
    have hxIcc : x ∈ Icc (1 : ℝ) (1 + (N : ℝ)) := by
      simpa [Set.uIcc_of_le hupper_ge] using hx
    exact hxIcc.1
  have hnonneg_ae :
      0 ≤ᵐ[volume.restrict (Ioc (1 : ℝ) (1 + (N : ℝ)))] g := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict (μ := volume)
      (s := Ioc (1 : ℝ) (1 + (N : ℝ))) measurableSet_Ioc] with x hx
    change 0 ≤ g x
    dsimp [g]
    have hxpos : 0 < x := zero_lt_one.trans hx.1
    exact div_nonneg zero_le_one (le_of_lt (hpos x hxpos))
  have hint_le :
      (∫ x in (1 : ℝ)..putnam_2008_a4_tower m, g x) ≤
        ∫ x in (1 : ℝ)..(1 + (N : ℝ)), g x :=
    intervalIntegral.integral_mono_interval le_rfl htower_ge hNupper hnonneg_ae hlarge_int
  have hanti_Icc : AntitoneOn g (Icc (1 : ℝ) (1 + (N : ℝ))) := by
    refine hant.mono ?_
    intro x hx
    exact hx.1
  have hsum_cmp :
      (∫ x in (1 : ℝ)..(1 + (N : ℝ)), g x) ≤
        ∑ n ∈ Finset.range N, g (1 + n) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (AntitoneOn.integral_le_sum (x₀ := (1 : ℝ)) (a := N) hanti_Icc)
  refine ⟨N, ?_⟩
  calc
    (m : ℝ) = ∫ x in (1 : ℝ)..putnam_2008_a4_tower m, g x := by
      simpa [g] using (putnam_2008_a4_integral_tower hf m).symm
    _ ≤ ∫ x in (1 : ℝ)..(1 + (N : ℝ)), g x := hint_le
    _ ≤ ∑ n ∈ Finset.range N, g (1 + n) := hsum_cmp
    _ = ∑ n ∈ Finset.range N, 1 / f (n + 1) := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      congr 1
      norm_num [g, Nat.cast_add, Nat.cast_one, add_comm]
/--
Define $f : \mathbb{R} \to \mathbb{R} by $f(x) = x$ if $x \leq e$ and $f(x) = x * f(\ln(x))$ if $x > e$. Does $\sum_{n=1}^{\infty} 1/(f(n))$ converge?
-/
theorem putnam_2008_a4
(f : ℝ → ℝ)
(hf : f = fun x => if x ≤ Real.exp 1 then x else x * (f (Real.log x)))
: (∃ r : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1/(f (n + 1))) atTop (𝓝 r)) ↔ putnam_2008_a4_solution :=
by
  constructor
  · intro hconv
    rcases hconv with ⟨r, hr⟩
    let S : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, 1 / f (n + 1)
    have hS_mono : Monotone S := by
      simpa [S] using putnam_2008_a4_partial_mono hf
    have hS_atTop : Tendsto S atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      let m : ℕ := Nat.ceil (max b 0)
      obtain ⟨N, hN⟩ := putnam_2008_a4_partial_ge_tower hf m
      refine ⟨N, ?_⟩
      intro a ha
      have hb_m : b ≤ (m : ℝ) := by
        have hbmax : b ≤ max b 0 := le_max_left b 0
        have hceil : max b 0 ≤ (m : ℝ) := by
          simpa [m] using Nat.le_ceil (max b 0)
        exact hbmax.trans hceil
      exact hb_m.trans (hN.trans (hS_mono ha))
    have hrS : Tendsto S atTop (𝓝 r) := by
      simpa [S] using hr
    exact (not_tendsto_nhds_of_tendsto_atTop hS_atTop r) hrS
  · intro hfalse
    exact False.elim hfalse
