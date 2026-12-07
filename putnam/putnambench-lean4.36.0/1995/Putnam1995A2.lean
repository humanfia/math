import Mathlib

open Filter Topology Real MeasureTheory Set
open scoped Topology

set_option maxHeartbeats 0

noncomputable section

abbrev putnam_1995_a2_solution : Set (ℝ × ℝ) := {ab | ab.1 = ab.2}
-- {x | let ⟨a,b⟩ := x; a = b}

private def A (c x : ℝ) : ℝ := sqrt (sqrt (x + c) - sqrt x)
private def B (c x : ℝ) : ℝ := sqrt (sqrt x - sqrt (x - c))
private def P (c y : ℝ) : ℝ := y ^ 5 / 5 + c ^ 2 / (3 * y ^ 3)
private def Q (a b t : ℝ) : ℝ := P a (A a t) - P b (B b t)
private def I (a b t : ℝ) : ℝ := ∫ x in Set.Icc b t, (A a x - B b x)
private def K : ℝ := 2 * sqrt 2 / 3

private lemma K_pos : 0 < K := by
  unfold K
  positivity

private lemma A_pos_of_pos {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : 0 < A c x := by
  unfold A
  have hlt : sqrt x < sqrt (x + c) := Real.sqrt_lt_sqrt hx.le (by linarith)
  exact Real.sqrt_pos.2 (sub_pos.2 hlt)

private lemma B_pos_of_le {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) : 0 < B c x := by
  unfold B
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have hxsub : 0 ≤ x - c := sub_nonneg.2 hx
  have hlt : sqrt (x - c) < sqrt x := Real.sqrt_lt_sqrt hxsub (by linarith)
  exact Real.sqrt_pos.2 (sub_pos.2 hlt)

private lemma P_hasDerivAt {c y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y => P c y) (y ^ 4 - c ^ 2 / y ^ 4) y := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (y ^ 4) y := by
    convert (hasDerivAt_pow 5 y).div_const 5 using 1
    norm_num
  have hden : HasDerivAt (fun y : ℝ => 3 * y ^ 3) (9 * y ^ 2) y := by
    convert (hasDerivAt_pow 3 y).const_mul (3 : ℝ) using 1
    norm_num <;> ring
  have hden_ne : 3 * y ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
  have h2raw : HasDerivAt (fun y : ℝ => c ^ 2 / (3 * y ^ 3))
      ((0 * (3 * y ^ 3) - c ^ 2 * (9 * y ^ 2)) / (3 * y ^ 3) ^ 2) y := by
    exact (hasDerivAt_const (x := y) (c := c ^ 2)).div hden hden_ne
  have h2 : HasDerivAt (fun y : ℝ => c ^ 2 / (3 * y ^ 3)) (-c ^ 2 / y ^ 4) y := by
    convert h2raw using 1
    field_simp [hy]
    ring
  unfold P
  convert h1.add h2 using 1
  · ring

private lemma A_algebra {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    let u := A c x
    ((u ^ 4 - c ^ 2 / u ^ 4) *
        ((1 / (2 * sqrt (x + c)) - 1 / (2 * sqrt x)) / (2 * u))) = u := by
  dsimp
  let p := sqrt (x + c)
  let q := sqrt x
  let u := A c x
  change ((u ^ 4 - c ^ 2 / u ^ 4) * ((1 / (2 * p) - 1 / (2 * q)) / (2 * u))) = u
  have hp : p ≠ 0 := by dsimp [p]; positivity
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have hlt : q < p := by
    dsimp [p, q]
    exact Real.sqrt_lt_sqrt hx.le (by linarith)
  have hu_pos : 0 < u := by
    dsimp [u, A, p, q] at *
    exact Real.sqrt_pos.2 (sub_pos.2 hlt)
  have hu : u ≠ 0 := hu_pos.ne'
  have hu2 : u ^ 2 = p - q := by
    dsimp [u, A, p, q]
    exact Real.sq_sqrt (sub_nonneg.2 hlt.le)
  have hc_eq : c = (p - q) * (p + q) := by
    dsimp [p, q]
    calc
      c = (x + c) - x := by ring
      _ = (sqrt (x + c)) ^ 2 - (sqrt x) ^ 2 := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ x + c), Real.sq_sqrt hx.le]
      _ = (sqrt (x + c) - sqrt x) * (sqrt (x + c) + sqrt x) := by ring
  have hc_eq_u : c = u ^ 2 * (p + q) := by
    rw [hu2, hc_eq]
  have hc2_div : c ^ 2 / u ^ 4 = (p + q) ^ 2 := by
    rw [hc_eq_u]
    field_simp [hu]
  have hu4 : u ^ 4 = (p - q) ^ 2 := by
    rw [← hu2]
    ring
  have hmain : u ^ 4 - c ^ 2 / u ^ 4 = -4 * p * q := by
    calc
      u ^ 4 - c ^ 2 / u ^ 4 = u ^ 4 - (p + q) ^ 2 := by rw [hc2_div]
      _ = (p - q) ^ 2 - (p + q) ^ 2 := by rw [hu4]
      _ = -4 * p * q := by ring
  have hfac : (1 / (2 * p) - 1 / (2 * q)) / (2 * u) = -u / (4 * p * q) := by
    field_simp [hp, hq, hu]
    nlinarith [hu2]
  rw [hmain, hfac]
  field_simp [hp, hq]

private lemma B_algebra {c x : ℝ} (hc : 0 < c) (hx : c < x) :
    let u := B c x
    ((u ^ 4 - c ^ 2 / u ^ 4) *
        ((1 / (2 * sqrt x) - 1 / (2 * sqrt (x - c))) / (2 * u))) = u := by
  dsimp
  let p := sqrt x
  let q := sqrt (x - c)
  let u := B c x
  change ((u ^ 4 - c ^ 2 / u ^ 4) * ((1 / (2 * p) - 1 / (2 * q)) / (2 * u))) = u
  have hxpos : 0 < x := lt_trans hc hx
  have hxsub : 0 < x - c := sub_pos.2 hx
  have hp : p ≠ 0 := by dsimp [p]; positivity
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have hlt : q < p := by
    dsimp [p, q]
    exact Real.sqrt_lt_sqrt (by positivity : 0 ≤ x - c) (by linarith)
  have hu_pos : 0 < u := by
    dsimp [u, B, p, q] at *
    exact Real.sqrt_pos.2 (sub_pos.2 hlt)
  have hu : u ≠ 0 := hu_pos.ne'
  have hu2 : u ^ 2 = p - q := by
    dsimp [u, B, p, q]
    exact Real.sq_sqrt (sub_nonneg.2 hlt.le)
  have hc_eq : c = (p - q) * (p + q) := by
    dsimp [p, q]
    calc
      c = x - (x - c) := by ring
      _ = (sqrt x) ^ 2 - (sqrt (x - c)) ^ 2 := by
        rw [Real.sq_sqrt hxpos.le, Real.sq_sqrt hxsub.le]
      _ = (sqrt x - sqrt (x - c)) * (sqrt x + sqrt (x - c)) := by ring
  have hc_eq_u : c = u ^ 2 * (p + q) := by
    rw [hu2, hc_eq]
  have hc2_div : c ^ 2 / u ^ 4 = (p + q) ^ 2 := by
    rw [hc_eq_u]
    field_simp [hu]
  have hu4 : u ^ 4 = (p - q) ^ 2 := by
    rw [← hu2]
    ring
  have hmain : u ^ 4 - c ^ 2 / u ^ 4 = -4 * p * q := by
    calc
      u ^ 4 - c ^ 2 / u ^ 4 = u ^ 4 - (p + q) ^ 2 := by rw [hc2_div]
      _ = (p - q) ^ 2 - (p + q) ^ 2 := by rw [hu4]
      _ = -4 * p * q := by ring
  have hfac : (1 / (2 * p) - 1 / (2 * q)) / (2 * u) = -u / (4 * p * q) := by
    field_simp [hp, hq, hu]
    nlinarith [hu2]
  rw [hmain, hfac]
  field_simp [hp, hq]

private lemma A_hasDerivAt {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun x => P c (A c x)) (A c x) x := by
  have hApos : 0 < A c x := A_pos_of_pos hc hx
  have hAderiv : HasDerivAt (fun x => A c x)
      ((1 / (2 * sqrt (x + c)) - 1 / (2 * sqrt x)) /
        (2 * sqrt (sqrt (x + c) - sqrt x))) x := by
    unfold A
    apply HasDerivAt.sqrt
    · simpa [Function.comp_def, one_mul] using
        (((Real.hasDerivAt_sqrt (by positivity : x + c ≠ 0)).comp x
            ((hasDerivAt_id x).add_const c)).fun_sub
          (Real.hasDerivAt_sqrt hx.ne'))
    · have hlt : sqrt x < sqrt (x + c) := Real.sqrt_lt_sqrt hx.le (by linarith)
      exact ne_of_gt (sub_pos.2 hlt)
  have hPderiv : HasDerivAt (fun y => P c y) ((A c x) ^ 4 - c ^ 2 / (A c x) ^ 4) (A c x) :=
    P_hasDerivAt hApos.ne'
  convert hPderiv.comp x hAderiv using 1 <;> first | rfl | exact (A_algebra hc hx).symm

private lemma B_hasDerivAt {c x : ℝ} (hc : 0 < c) (hx : c < x) :
    HasDerivAt (fun x => P c (B c x)) (B c x) x := by
  have hxpos : 0 < x := lt_trans hc hx
  have hxsub : 0 < x - c := sub_pos.2 hx
  have hBpos : 0 < B c x := B_pos_of_le hc hx.le
  have hBderiv : HasDerivAt (fun x => B c x)
      ((1 / (2 * sqrt x) - 1 / (2 * sqrt (x - c))) /
        (2 * sqrt (sqrt x - sqrt (x - c)))) x := by
    unfold B
    apply HasDerivAt.sqrt
    · simpa [Function.comp_def, one_mul] using
        ((Real.hasDerivAt_sqrt hxpos.ne').fun_sub
          ((Real.hasDerivAt_sqrt (by positivity : x - c ≠ 0)).comp x
            ((hasDerivAt_id x).sub_const c)))
    · have hlt : sqrt (x - c) < sqrt x := Real.sqrt_lt_sqrt hxsub.le (by linarith)
      exact ne_of_gt (sub_pos.2 hlt)
  have hPderiv : HasDerivAt (fun y => P c y) ((B c x) ^ 4 - c ^ 2 / (B c x) ^ 4) (B c x) :=
    P_hasDerivAt hBpos.ne'
  convert hPderiv.comp x hBderiv using 1 <;> first | rfl | exact (B_algebra hc hx).symm

private lemma A_le_B_diag_le {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) : A c x ≤ B c x := by
  unfold A B
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have hxc : 0 ≤ x - c := sub_nonneg.2 hx
  let p := sqrt (x + c)
  let q := sqrt x
  let r := sqrt (x - c)
  have hqr_pos : 0 < q + r := by dsimp [q, r]; positivity
  have hr_le_p : r ≤ p := by
    dsimp [p, r]
    exact Real.sqrt_le_sqrt (by linarith : x - c ≤ x + c)
  have hden : q + r ≤ p + q := by linarith
  have hleft : p - q = c / (p + q) := by
    dsimp [p, q]
    field_simp [show sqrt (x + c) + sqrt x ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x + c), Real.sq_sqrt hx0.le]
  have hright : q - r = c / (q + r) := by
    dsimp [q, r]
    field_simp [show sqrt x + sqrt (x - c) ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt hx0.le, Real.sq_sqrt hxc]
  apply Real.sqrt_le_sqrt
  rw [hleft, hright]
  exact div_le_div_of_nonneg_left hc.le hqr_pos hden

private lemma B_sq_eq {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) :
    (B c x) ^ 2 = c / (sqrt x + sqrt (x - c)) := by
  unfold B
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have hxc : 0 ≤ x - c := sub_nonneg.2 hx
  have hden : sqrt x + sqrt (x - c) ≠ 0 := by positivity
  rw [Real.sq_sqrt]
  · field_simp [hden]
    nlinarith [Real.sq_sqrt hx0.le, Real.sq_sqrt hxc]
  · exact sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith : x - c ≤ x))

private lemma B_fourth_le {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) : (B c x) ^ 4 ≤ c := by
  have hsq := B_sq_eq hc hx
  have hden_ge : sqrt c ≤ sqrt x + sqrt (x - c) := by
    have hs : sqrt c ≤ sqrt x := Real.sqrt_le_sqrt hx
    linarith [Real.sqrt_nonneg (x - c)]
  have hsq_le : (B c x) ^ 2 ≤ sqrt c := by
    rw [hsq]
    have := div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.2 hc) hden_ge
    have hc_sqrt : c / sqrt c = sqrt c := by
      field_simp [(Real.sqrt_pos.2 hc).ne']
      rw [Real.sq_sqrt hc.le]
    simpa [hc_sqrt] using this
  calc
    (B c x) ^ 4 = ((B c x) ^ 2) ^ 2 := by ring
    _ ≤ (sqrt c) ^ 2 := by exact pow_le_pow_left₀ (sq_nonneg _) hsq_le 2
    _ = c := Real.sq_sqrt hc.le

private lemma P_antitone_segment {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (huv : u ≤ v)
    (hv4 : v ^ 4 ≤ c) : P c v ≤ P c u := by
  have hanti : AntitoneOn (fun y => P c y) (Icc u v) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u v)
    · unfold P
      apply ContinuousOn.add
      · exact ((continuousOn_id.pow 5).div_const 5)
      · exact (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 3)) (by
          intro y hy
          have hypos : 0 < y := lt_of_lt_of_le hu hy.1
          show (3 : ℝ) * y ^ 3 ≠ 0
          positivity))
    · intro y hy
      exact (P_hasDerivAt (by
        rw [interior_Icc] at hy
        exact ne_of_gt (lt_of_lt_of_le hu (le_of_lt hy.1)))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(P_hasDerivAt (by
        rw [interior_Icc] at hy
        exact ne_of_gt (lt_of_lt_of_le hu (le_of_lt hy.1)))).deriv]
      rw [interior_Icc] at hy
      have hypos : 0 < y := lt_of_lt_of_le hu (le_of_lt hy.1)
      have hyv : y ≤ v := le_of_lt hy.2
      have hy4le : y ^ 4 ≤ c := le_trans (pow_le_pow_left₀ hypos.le hyv 4) hv4
      have hy4pos : 0 < y ^ 4 := by positivity
      have hyle : y ^ 4 ≤ c ^ 2 / y ^ 4 := by
        rw [le_div_iff₀ hy4pos]
        nlinarith [hy4le, sq_nonneg (y ^ 4), sq_nonneg c]
      linarith
  exact hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv

private lemma Q_diag_nonneg {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) : 0 ≤ Q c c x := by
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  have hApos : 0 < A c x := A_pos_of_pos hc hx0
  have hAleB : A c x ≤ B c x := A_le_B_diag_le hc hx
  have hB4 : (B c x) ^ 4 ≤ c := B_fourth_le hc hx
  have hP := P_antitone_segment hc hApos hAleB hB4
  unfold Q
  linarith

private lemma PA_continuousOn_Ici {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t => P c (A c t)) (Ici c) := by
  have hA : ContinuousOn (fun t => A c t) (Ici c) := by unfold A; fun_prop
  unfold P
  apply ContinuousOn.add
  · exact (hA.pow 5).div_const 5
  · exact (continuousOn_const.div (continuousOn_const.mul (hA.pow 3)) (by
      intro x hx
      have hxc : c ≤ x := by simpa using hx
      have hx0 : 0 < x := lt_of_lt_of_le hc hxc
      have hpos : 0 < A c x := A_pos_of_pos hc hx0
      show (3 : ℝ) * A c x ^ 3 ≠ 0
      positivity))

private lemma PB_continuousOn_Ici {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t => P c (B c t)) (Ici c) := by
  have hB : ContinuousOn (fun t => B c t) (Ici c) := by unfold B; fun_prop
  unfold P
  apply ContinuousOn.add
  · exact (hB.pow 5).div_const 5
  · exact (continuousOn_const.div (continuousOn_const.mul (hB.pow 3)) (by
      intro x hx
      have hxc : c ≤ x := by simpa using hx
      have hpos : 0 < B c x := B_pos_of_le hc hxc
      show (3 : ℝ) * B c x ^ 3 ≠ 0
      positivity))

private lemma Q_diag_antitoneOn {c : ℝ} (hc : 0 < c) : AntitoneOn (fun t => Q c c t) (Ici c) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici c)
  · unfold Q
    exact (PA_continuousOn_Ici hc).sub (PB_continuousOn_Ici hc)
  · intro x hx
    rw [interior_Ici] at hx
    exact ((A_hasDerivAt hc (lt_trans hc hx)).sub (B_hasDerivAt hc hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    unfold Q
    have hderiv : HasDerivAt (fun t => P c (A c t) - P c (B c t)) (A c x - B c x) x := by
      simpa [Pi.sub_apply] using ((A_hasDerivAt hc (lt_trans hc hx)).fun_sub (B_hasDerivAt hc hx))
    rw [hderiv.deriv]
    exact sub_nonpos.2 (A_le_B_diag_le hc hx.le)

private lemma Q_diag_tendsto (c : ℝ) (hc : 0 < c) :
    ∃ L : ℝ, Tendsto (fun t : ℝ => Q c c t) atTop (𝓝 L) := by
  let g : Ici c → ℝ := fun x => Q c c x
  have hganti : Antitone g := by
    intro x y hxy
    exact Q_diag_antitoneOn hc x.2 y.2 hxy
  have hbdd : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Q_diag_nonneg hc x.2
  refine ⟨⨅ x, g x, ?_⟩
  exact (tendsto_comp_val_Ici_atTop (a := c) (f := fun t : ℝ => Q c c t)).1
    (tendsto_atTop_ciInf hganti hbdd)

private lemma tendsto_sqrt_add_div_sqrt (c : ℝ) :
    Tendsto (fun t : ℝ => sqrt (t + c) / sqrt t) atTop (𝓝 1) := by
  have hbase0 : Tendsto (fun t : ℝ => (1 : ℝ) + c / t) atTop (𝓝 ((1 : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_id.const_div_atTop c)
  have hbase : Tendsto (fun t : ℝ => (t + c) / t) atTop (𝓝 1) := by
    have hcong : (fun t : ℝ => (1 : ℝ) + c / t) =ᶠ[atTop] (fun t : ℝ => (t + c) / t) := by
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
      field_simp [ht]
    simpa using hbase0.congr' hcong
  have hsqrt' : Tendsto (fun t : ℝ => sqrt ((t + c) / t)) atTop (𝓝 1) := by
    simpa using hbase.sqrt
  refine hsqrt'.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with t ht
  have htc : 0 ≤ t + c := by
    have hneg : -c < t := lt_of_le_of_lt (le_max_right 0 (-c)) ht
    linarith
  rw [Real.sqrt_div htc t]

private lemma tendsto_Dplus_div_sqrt (c : ℝ) :
    Tendsto (fun t : ℝ => (sqrt (t + c) + sqrt t) / sqrt t) atTop (𝓝 2) := by
  have h : Tendsto (fun t : ℝ => sqrt (t + c) / sqrt t + (1 : ℝ)) atTop (𝓝 (1 + 1 : ℝ)) :=
    (tendsto_sqrt_add_div_sqrt c).add tendsto_const_nhds
  have hcong : (fun t : ℝ => sqrt (t + c) / sqrt t + (1 : ℝ)) =ᶠ[atTop]
      (fun t : ℝ => (sqrt (t + c) + sqrt t) / sqrt t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs : sqrt t ≠ 0 := by positivity
    field_simp [hs]
  simpa [one_add_one_eq_two] using h.congr' hcong

private lemma tendsto_Dminus_div_sqrt (c : ℝ) :
    Tendsto (fun t : ℝ => (sqrt t + sqrt (t - c)) / sqrt t) atTop (𝓝 2) := by
  have h : Tendsto (fun t : ℝ => (1 : ℝ) + sqrt (t - c) / sqrt t) atTop (𝓝 (1 + 1 : ℝ)) :=
    tendsto_const_nhds.add (tendsto_sqrt_add_div_sqrt (-c))
  have hcong : (fun t : ℝ => (1 : ℝ) + sqrt (t - c) / sqrt t) =ᶠ[atTop]
      (fun t : ℝ => (sqrt t + sqrt (t - c)) / sqrt t) := by
    filter_upwards [eventually_gt_atTop (max 0 c)] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left 0 c) ht
    have hs : sqrt t ≠ 0 := by positivity
    field_simp [hs]
  simpa [one_add_one_eq_two, sub_eq_add_neg] using h.congr' hcong

private lemma A_sq_mul_sqrt_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => (A c t) ^ 2 * sqrt t) atTop (𝓝 (c / 2)) := by
  have hD := tendsto_Dplus_div_sqrt c
  have hlim : Tendsto (fun t : ℝ => c / ((sqrt (t + c) + sqrt t) / sqrt t)) atTop (𝓝 (c / 2)) := by
    exact tendsto_const_nhds.div hD (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left 0 (-c)) ht
  have htc : 0 < t + c := by
    have hneg : -c < t := lt_of_le_of_lt (le_max_right 0 (-c)) ht
    linarith
  have hden : sqrt (t + c) + sqrt t ≠ 0 := by positivity
  have hs : sqrt t ≠ 0 := by positivity
  have hsq : (A c t) ^ 2 = c / (sqrt (t + c) + sqrt t) := by
    unfold A
    rw [Real.sq_sqrt]
    · field_simp [hden]
      nlinarith [Real.sq_sqrt htc.le, Real.sq_sqrt ht0.le]
    · exact sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith : t ≤ t + c))
  rw [hsq]
  field_simp [hden, hs]

private lemma B_sq_mul_sqrt_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => (B c t) ^ 2 * sqrt t) atTop (𝓝 (c / 2)) := by
  have hD := tendsto_Dminus_div_sqrt c
  have hlim : Tendsto (fun t : ℝ => c / ((sqrt t + sqrt (t - c)) / sqrt t)) atTop (𝓝 (c / 2)) := by
    exact tendsto_const_nhds.div hD (by norm_num)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop c] with t ht
  have ht0 : 0 < t := lt_trans hc ht
  have hden : sqrt t + sqrt (t - c) ≠ 0 := by positivity
  have hs : sqrt t ≠ 0 := by positivity
  have hsq : (B c t) ^ 2 = c / (sqrt t + sqrt (t - c)) := B_sq_eq hc ht.le
  rw [hsq]
  field_simp [hden, hs]

private lemma lead_coeff_eq {c : ℝ} (hc : 0 < c) :
    c ^ 2 / (3 * (c / 2) ^ ((3 : ℝ) / 2)) = K * sqrt c := by
  unfold K
  rw [sqrt_eq_rpow]
  have hc0 : 0 ≤ c := hc.le
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [Real.div_rpow hc0 h2]
  rw [show (c : ℝ) ^ ((3 : ℝ) / 2) = c ^ (1 + (1 / 2 : ℝ)) by ring_nf]
  rw [Real.rpow_add hc 1 (1 / 2 : ℝ)]
  rw [Real.rpow_one]
  rw [show (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 ^ (1 + (1 / 2 : ℝ)) by ring_nf]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (1 / 2 : ℝ)]
  rw [Real.rpow_one]
  rw [← sqrt_eq_rpow]
  field_simp [hc.ne', (Real.sqrt_pos.2 hc).ne', (by norm_num : (3 : ℝ) ≠ 0),
    (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.sq_sqrt hc.le]

private lemma sqrt_t_tendsto_atTop : Tendsto (fun t : ℝ => sqrt t) atTop atTop := by
  simpa [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))

private lemma A_tendsto_zero (c : ℝ) (hc : 0 < c) : Tendsto (fun t : ℝ => A c t) atTop (𝓝 0) := by
  have hsq := A_sq_mul_sqrt_tendsto c hc
  have hA2 : Tendsto (fun t : ℝ => (A c t) ^ 2) atTop (𝓝 0) := by
    have hdiv := hsq.div_atTop sqrt_t_tendsto_atTop
    have hcong : (fun t : ℝ => (A c t) ^ 2 * sqrt t / sqrt t) =ᶠ[atTop]
        (fun t : ℝ => (A c t) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hs : sqrt t ≠ 0 := by positivity
      field_simp [hs]
    simpa using hdiv.congr' hcong
  have hsqrt := hA2.sqrt
  have hcong : (fun t : ℝ => sqrt ((A c t) ^ 2)) =ᶠ[atTop] (fun t : ℝ => A c t) := by
    filter_upwards [eventually_gt_atTop (max 0 (-c))] with t ht
    have hApos : 0 ≤ A c t := by unfold A; positivity
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hApos]
  simpa using hsqrt.congr' hcong

private lemma B_tendsto_zero (c : ℝ) (hc : 0 < c) : Tendsto (fun t : ℝ => B c t) atTop (𝓝 0) := by
  have hsq := B_sq_mul_sqrt_tendsto c hc
  have hB2 : Tendsto (fun t : ℝ => (B c t) ^ 2) atTop (𝓝 0) := by
    have hdiv := hsq.div_atTop sqrt_t_tendsto_atTop
    have hcong : (fun t : ℝ => (B c t) ^ 2 * sqrt t / sqrt t) =ᶠ[atTop]
        (fun t : ℝ => (B c t) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hs : sqrt t ≠ 0 := by positivity
      field_simp [hs]
    simpa using hdiv.congr' hcong
  have hsqrt := hB2.sqrt
  have hcong : (fun t : ℝ => sqrt ((B c t) ^ 2)) =ᶠ[atTop] (fun t : ℝ => B c t) := by
    filter_upwards [eventually_gt_atTop c] with t ht
    have hBnonneg : 0 ≤ B c t := by unfold B; positivity
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hBnonneg]
  simpa using hsqrt.congr' hcong

private lemma pow32_eq {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    (u ^ 2 * sqrt t) ^ ((3 : ℝ) / 2) = u ^ 3 * t ^ ((3 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow]
  rw [Real.mul_rpow (sq_nonneg u) (Real.rpow_nonneg ht.le ((1 : ℝ) / 2))]
  conv_lhs =>
    rw [show u ^ 2 = u ^ (2 : ℝ) by exact (Real.rpow_natCast u 2).symm]
  rw [← Real.rpow_mul hu.le (2 : ℝ) ((3 : ℝ) / 2)]
  rw [← Real.rpow_mul ht.le ((1 : ℝ) / 2) ((3 : ℝ) / 2)]
  norm_num

private lemma A_primitive_scaled_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => P c (A c t) / t ^ ((3 : ℝ) / 4)) atTop (𝓝 (K * sqrt c)) := by
  have hA0 := A_tendsto_zero c hc
  have hterm1 : Tendsto (fun t : ℝ => ((A c t) ^ 5 / 5) / t ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
    have hn : Tendsto (fun t : ℝ => (A c t) ^ 5 / 5) atTop (𝓝 0) := by
      simpa using ((hA0.pow 5).div_const (5 : ℝ))
    exact hn.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 / 4 : ℝ)))
  have hscaled := A_sq_mul_sqrt_tendsto c hc
  have hden : Tendsto (fun t : ℝ => ((A c t) ^ 2 * sqrt t) ^ ((3 : ℝ) / 2)) atTop
      (𝓝 ((c / 2) ^ ((3 : ℝ) / 2))) := by
    exact hscaled.rpow_const (Or.inl (by positivity : c / 2 ≠ 0))
  have hterm2lim : Tendsto
      (fun t : ℝ => (c ^ 2 / 3) / (((A c t) ^ 2 * sqrt t) ^ ((3 : ℝ) / 2))) atTop
      (𝓝 ((c ^ 2 / 3) / ((c / 2) ^ ((3 : ℝ) / 2)))) := by
    exact tendsto_const_nhds.div hden (by positivity)
  have hterm2 : Tendsto (fun t : ℝ => (c ^ 2 / (3 * (A c t) ^ 3)) / t ^ ((3 : ℝ) / 4)) atTop
      (𝓝 (K * sqrt c)) := by
    have hraw : Tendsto (fun t : ℝ => (c ^ 2 / (3 * (A c t) ^ 3)) / t ^ ((3 : ℝ) / 4)) atTop
        (𝓝 ((c ^ 2 / 3) / ((c / 2) ^ ((3 : ℝ) / 2)))) := by
      refine hterm2lim.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 (-c))] with t ht
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left 0 (-c)) ht
      have hApos : 0 < A c t := by
        exact A_pos_of_pos hc ht0
      rw [pow32_eq hApos ht0]
      field_simp [hApos.ne', (Real.rpow_pos_of_pos ht0 ((3 : ℝ) / 4)).ne']
    have hcoeff : (c ^ 2 / 3) / ((c / 2) ^ ((3 : ℝ) / 2)) = K * sqrt c := by
      rw [← lead_coeff_eq hc]
      field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < c / 2) ((3 : ℝ) / 2)).ne']
    simpa [hcoeff] using hraw
  have hsum := hterm1.add hterm2
  unfold P
  convert hsum using 1
  · ext t
    ring
  · ring_nf

private lemma B_primitive_scaled_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => P c (B c t) / t ^ ((3 : ℝ) / 4)) atTop (𝓝 (K * sqrt c)) := by
  have hB0 := B_tendsto_zero c hc
  have hterm1 : Tendsto (fun t : ℝ => ((B c t) ^ 5 / 5) / t ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
    have hn : Tendsto (fun t : ℝ => (B c t) ^ 5 / 5) atTop (𝓝 0) := by
      simpa using ((hB0.pow 5).div_const (5 : ℝ))
    exact hn.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 / 4 : ℝ)))
  have hscaled := B_sq_mul_sqrt_tendsto c hc
  have hden : Tendsto (fun t : ℝ => ((B c t) ^ 2 * sqrt t) ^ ((3 : ℝ) / 2)) atTop
      (𝓝 ((c / 2) ^ ((3 : ℝ) / 2))) := by
    exact hscaled.rpow_const (Or.inl (by positivity : c / 2 ≠ 0))
  have hterm2lim : Tendsto
      (fun t : ℝ => (c ^ 2 / 3) / (((B c t) ^ 2 * sqrt t) ^ ((3 : ℝ) / 2))) atTop
      (𝓝 ((c ^ 2 / 3) / ((c / 2) ^ ((3 : ℝ) / 2)))) := by
    exact tendsto_const_nhds.div hden (by positivity)
  have hterm2 : Tendsto (fun t : ℝ => (c ^ 2 / (3 * (B c t) ^ 3)) / t ^ ((3 : ℝ) / 4)) atTop
      (𝓝 (K * sqrt c)) := by
    have hraw : Tendsto (fun t : ℝ => (c ^ 2 / (3 * (B c t) ^ 3)) / t ^ ((3 : ℝ) / 4)) atTop
        (𝓝 ((c ^ 2 / 3) / ((c / 2) ^ ((3 : ℝ) / 2)))) := by
      refine hterm2lim.congr' ?_
      filter_upwards [eventually_gt_atTop c] with t ht
      have ht0 : 0 < t := lt_trans hc ht
      have hBpos : 0 < B c t := B_pos_of_le hc ht.le
      rw [pow32_eq hBpos ht0]
      field_simp [hBpos.ne', (Real.rpow_pos_of_pos ht0 ((3 : ℝ) / 4)).ne']
    have hcoeff : (c ^ 2 / 3) / ((c / 2) ^ ((3 : ℝ) / 2)) = K * sqrt c := by
      rw [← lead_coeff_eq hc]
      field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < c / 2) ((3 : ℝ) / 2)).ne']
    simpa [hcoeff] using hraw
  have hsum := hterm1.add hterm2
  unfold P
  convert hsum using 1
  · ext t
    ring
  · ring_nf

private lemma Q_scaled_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => Q a b t / t ^ ((3 : ℝ) / 4)) atTop
      (𝓝 (K * sqrt a - K * sqrt b)) := by
  have hA := A_primitive_scaled_tendsto a ha
  have hB := B_primitive_scaled_tendsto b hb
  have h := hA.sub hB
  unfold Q
  convert h using 1
  · ext t
    rw [sub_div]

private lemma Q_tendsto_atTop_of_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    Tendsto (fun t : ℝ => Q a b t) atTop atTop := by
  have hdiv := Q_scaled_tendsto ha hb
  have hsqrt : sqrt b < sqrt a := Real.sqrt_lt_sqrt hb.le hba
  have hcoeff_pos : 0 < K * sqrt a - K * sqrt b := by
    have hmul : K * sqrt b < K * sqrt a := mul_lt_mul_of_pos_left hsqrt K_pos
    linarith
  have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 / 4 : ℝ))
  have hprod := hdiv.pos_mul_atTop hcoeff_pos hpow
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hden : t ^ ((3 : ℝ) / 4) ≠ 0 := by positivity
  field_simp [hden]

private lemma Q_tendsto_atBot_of_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    Tendsto (fun t : ℝ => Q a b t) atTop atBot := by
  have hdiv := Q_scaled_tendsto ha hb
  have hsqrt : sqrt a < sqrt b := Real.sqrt_lt_sqrt ha.le hab
  have hcoeff_neg : K * sqrt a - K * sqrt b < 0 := by
    have hmul : K * sqrt a < K * sqrt b := mul_lt_mul_of_pos_left hsqrt K_pos
    linarith
  have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 / 4 : ℝ))
  have hprod := hdiv.neg_mul_atTop hcoeff_neg hpow
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hden : t ^ ((3 : ℝ) / 4) ≠ 0 := by positivity
  field_simp [hden]

private lemma integral_eq_Q {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hbt : b ≤ t) :
    I a b t = Q a b t - Q a b b := by
  have hAint : IntervalIntegrable (fun x => A a x) volume b t := by
    have hcont : Continuous (fun x => A a x) := by unfold A; fun_prop
    exact hcont.intervalIntegrable b t
  have hBint : IntervalIntegrable (fun x => B b x) volume b t := by
    have hcont : Continuous (fun x => B b x) := by unfold B; fun_prop
    exact hcont.intervalIntegrable b t
  have hAeval : ∫ x in b..t, A a x = P a (A a t) - P a (A a b) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [uIcc_of_le hbt] at hx
      exact A_hasDerivAt ha (lt_of_lt_of_le hb hx.1)
    · exact hAint
  have hBeval : ∫ x in b..t, B b x = P b (B b t) - P b (B b b) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbt
    · exact (PB_continuousOn_Ici hb).mono (Icc_subset_Ici_self)
    · intro x hx
      exact B_hasDerivAt hb hx.1
    · exact hBint
  unfold I Q
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbt]
  rw [intervalIntegral.integral_sub hAint hBint, hAeval, hBeval]
  ring

private lemma I_tendsto_nhds_of_diag {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, Tendsto (fun t : ℝ => I a a t) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := Q_diag_tendsto a ha
  refine ⟨L - Q a a a, ?_⟩
  have hshift : Tendsto (fun t : ℝ => Q a a t - Q a a a) atTop (𝓝 (L - Q a a a)) :=
    hL.sub tendsto_const_nhds
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  exact (integral_eq_Q ha ha ht).symm

private lemma I_tendsto_atTop_of_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    Tendsto (fun t : ℝ => I a b t) atTop atTop := by
  have hQ := Q_tendsto_atTop_of_gt ha hb hba
  have hshift := tendsto_atTop_add_const_right atTop (-(Q a b b)) hQ
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop b] with t ht
  rw [← sub_eq_add_neg]
  exact (integral_eq_Q ha hb ht).symm

private lemma I_tendsto_atBot_of_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    Tendsto (fun t : ℝ => I a b t) atTop atBot := by
  have hQ := Q_tendsto_atBot_of_lt ha hb hab
  have hshift := tendsto_atBot_add_const_right atTop (-(Q a b b)) hQ
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop b] with t ht
  rw [← sub_eq_add_neg]
  exact (integral_eq_Q ha hb ht).symm

private theorem putnam_1995_a2_core {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((∃ limit : ℝ, Tendsto (fun t : ℝ => I a b t) atTop (𝓝 limit)) ↔ a = b) := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact (not_tendsto_nhds_of_tendsto_atBot (I_tendsto_atBot_of_lt ha hb hab) L) hL
    · exact (not_tendsto_nhds_of_tendsto_atTop (I_tendsto_atTop_of_gt ha hb hba) L) hL
  · intro h
    subst b
    exact I_tendsto_nhds_of_diag ha

/--
For what pairs $(a,b)$ of positive real numbers does the improper integral \[ \int_{b}^{\infty} \left( \sqrt{\sqrt{x+a}-\sqrt{x}} - \sqrt{\sqrt{x}-\sqrt{x-b}} \right)\,dx \] converge?
-/
theorem putnam_1995_a2
(habconv : (ℝ × ℝ) → Prop)
(habconv_def : habconv = fun ⟨a,b⟩ =>
∃ limit : ℝ, Tendsto (fun t : ℝ => ∫ x in (Set.Icc b t), (sqrt (sqrt (x + a) - sqrt x) - sqrt (sqrt x - sqrt (x - b)))) atTop (𝓝 limit))
: ∀ ab : ℝ × ℝ, ab.1 > 0 ∧ ab.2 > 0 → (habconv ab ↔ ab ∈ putnam_1995_a2_solution) := by
  subst habconv
  intro ab hpos
  rcases ab with ⟨a, b⟩
  simpa [putnam_1995_a2_solution, I, A, B] using putnam_1995_a2_core hpos.1 hpos.2
