import Mathlib

open Topology Filter Set

set_option maxHeartbeats 800000

lemma putnam_2001_b5_second_order_closed_form
  {a b r s : ℝ} (hrs : r ≠ s)
  (hr : r ^ 2 = a * r + b) (hs : s ^ 2 = a * s + b)
  (u : ℕ → ℝ) (hrec : ∀ n : ℕ, u (n + 2) = a * u (n + 1) + b * u n) :
  ∀ n : ℕ,
    u n = ((u 1 - s * u 0) / (r - s)) * r ^ n +
      ((r * u 0 - u 1) / (r - s)) * s ^ n := by
  let A : ℝ := (u 1 - s * u 0) / (r - s)
  let B : ℝ := (r * u 0 - u 1) / (r - s)
  let v : ℕ → ℝ := fun n => A * r ^ n + B * s ^ n
  have h0 : u 0 = v 0 := by
    dsimp [v, A, B]
    field_simp [sub_ne_zero.mpr hrs]
    ring
  have h1 : u 1 = v 1 := by
    dsimp [v, A, B]
    field_simp [sub_ne_zero.mpr hrs]
    ring
  have hstep : ∀ n : ℕ, v (n + 2) = a * v (n + 1) + b * v n := by
    intro n
    dsimp [v]
    rw [show r ^ (n + 2) = r ^ n * r ^ 2 by ring,
      show s ^ (n + 2) = s ^ n * s ^ 2 by ring,
      show r ^ (n + 1) = r ^ n * r by ring,
      show s ^ (n + 1) = s ^ n * s by ring]
    rw [hr, hs]
    ring
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 =>
      calc
        u (n + 2) = a * u (n + 1) + b * u n := hrec n
        _ = a * v (n + 1) + b * v n := by rw [ih1, ih0]
        _ = v (n + 2) := (hstep n).symm

lemma putnam_2001_b5_tendsto_alternating_sign_zero {u : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto u atTop (𝓝 L))
    (heven : ∀ n : ℕ, 0 < u (2 * n))
    (hodd : ∀ n : ℕ, u (2 * n + 1) < 0) : L = 0 := by
  rcases lt_trichotomy L 0 with hL | hL | hL
  · have hev : ∀ᶠ n : ℕ in atTop, u n < 0 := hlim.eventually (eventually_lt_nhds hL)
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    have hneg : u (2 * N) < 0 := hN (2 * N) (by omega)
    have hpos : 0 < u (2 * N) := heven N
    linarith
  · exact hL
  · have hev : ∀ᶠ n : ℕ in atTop, 0 < u n := hlim.eventually (eventually_gt_nhds hL)
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    have hpos : 0 < u (2 * N + 1) := hN (2 * N + 1) (by omega)
    have hneg : u (2 * N + 1) < 0 := hodd N
    linarith

lemma putnam_2001_b5_coeff_pos_root_zero_of_alternating
    {c d A B : ℝ} (hc : 0 < c) (hdc : |d / c| < 1)
    (heven : ∀ n : ℕ, 0 < A * c ^ (2 * n) + B * d ^ (2 * n))
    (hodd : ∀ n : ℕ, A * c ^ (2 * n + 1) + B * d ^ (2 * n + 1) < 0) :
    A = 0 := by
  let u : ℕ → ℝ := fun n => (A * c ^ n + B * d ^ n) / c ^ n
  have hcne : c ≠ 0 := ne_of_gt hc
  have hlim_eq : ∀ n : ℕ, u n = A + B * (d / c) ^ n := by
    intro n
    dsimp [u]
    field_simp [pow_ne_zero n hcne]
    rw [div_pow]
    field_simp [pow_ne_zero n hcne]
  have hbase : Tendsto (fun n : ℕ => A + B * (d / c) ^ n) atTop (𝓝 A) := by
    simpa using (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hdc)))
  have hlim : Tendsto u atTop (𝓝 A) := by
    exact hbase.congr' (Filter.Eventually.of_forall fun n => (hlim_eq n).symm)
  exact putnam_2001_b5_tendsto_alternating_sign_zero hlim
    (by intro n; dsimp [u]; exact div_pos (heven n) (pow_pos hc _))
    (by intro n; dsimp [u]; exact div_neg_of_neg_of_pos (hodd n) (pow_pos hc _))

lemma putnam_2001_b5_coeff_pos_root_zero_of_alternating_neg
    {c d A B : ℝ} (hc : 0 < c) (hdc : |d / c| < 1)
    (heven : ∀ n : ℕ, A * c ^ (2 * n) + B * d ^ (2 * n) < 0)
    (hodd : ∀ n : ℕ, 0 < A * c ^ (2 * n + 1) + B * d ^ (2 * n + 1)) :
    A = 0 := by
  have h := putnam_2001_b5_coeff_pos_root_zero_of_alternating
    (c := c) (d := d) (A := -A) (B := -B) hc hdc
    (by intro n; have := heven n; linarith)
    (by intro n; have := hodd n; linarith)
  linarith

lemma putnam_2001_b5_coeff_neg_root_zero_of_const_pos
    {r s A B : ℝ} (hs : s < 0) (hrs : |r / s| < 1)
    (hpos : ∀ n : ℕ, 0 < A * r ^ n + B * s ^ n) : B = 0 := by
  let u : ℕ → ℝ := fun n => (A * r ^ n + B * s ^ n) / s ^ n
  have hsne : s ≠ 0 := ne_of_lt hs
  have hs_even_pos : ∀ n : ℕ, 0 < s ^ (2 * n) := by
    intro n
    rw [show s ^ (2 * n) = (s ^ 2) ^ n by ring]
    exact pow_pos (sq_pos_of_ne_zero hsne) n
  have hs_odd_neg : ∀ n : ℕ, s ^ (2 * n + 1) < 0 := by
    intro n
    rw [show s ^ (2 * n + 1) = s ^ (2 * n) * s by ring]
    exact mul_neg_of_pos_of_neg (hs_even_pos n) hs
  have hlim_eq : ∀ n : ℕ, u n = A * (r / s) ^ n + B := by
    intro n
    dsimp [u]
    field_simp [pow_ne_zero n hsne]
    rw [div_pow]
    field_simp [pow_ne_zero n hsne]
  have hbase : Tendsto (fun n : ℕ => A * (r / s) ^ n + B) atTop (𝓝 B) := by
    simpa using ((tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrs)).add tendsto_const_nhds)
  have hlim : Tendsto u atTop (𝓝 B) := by
    exact hbase.congr' (Filter.Eventually.of_forall fun n => (hlim_eq n).symm)
  exact putnam_2001_b5_tendsto_alternating_sign_zero hlim
    (by intro n; dsimp [u]; exact div_pos (hpos (2 * n)) (hs_even_pos n))
    (by intro n; dsimp [u]; exact div_neg_of_pos_of_neg (hpos (2 * n + 1)) (hs_odd_neg n))

lemma putnam_2001_b5_coeff_neg_root_zero_of_const_neg
    {r s A B : ℝ} (hs : s < 0) (hrs : |r / s| < 1)
    (hneg : ∀ n : ℕ, A * r ^ n + B * s ^ n < 0) : B = 0 := by
  have h := putnam_2001_b5_coeff_neg_root_zero_of_const_pos
    (r := r) (s := s) (A := -A) (B := -B) hs hrs
    (by intro n; have := hneg n; linarith)
  linarith

lemma putnam_2001_b5_strictMono_iterate_ge_of_lt_apply
    {F : ℝ → ℝ} (hF : StrictMono F) {x : ℝ} (hx : x < F x) :
    ∀ n : ℕ, 1 ≤ n → F x ≤ F^[n] x := by
  have hstep : ∀ n : ℕ, F^[n] x < F^[n + 1] x := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
        simpa [Function.iterate_succ_apply'] using hF ih
  have hge_succ : ∀ k : ℕ, F x ≤ F^[k + 1] x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact le_trans ih (le_of_lt (hstep (k + 1)))
  intro n hn
  cases n with
  | zero => omega
  | succ k => exact hge_succ k

lemma putnam_2001_b5_strictMono_iterate_le_of_apply_lt
    {F : ℝ → ℝ} (hF : StrictMono F) {x : ℝ} (hx : F x < x) :
    ∀ n : ℕ, 1 ≤ n → F^[n] x ≤ F x := by
  have hstep : ∀ n : ℕ, F^[n + 1] x < F^[n] x := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
        simpa [Function.iterate_succ_apply'] using hF ih
  have hle_succ : ∀ k : ℕ, F^[k + 1] x ≤ F x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact le_trans (le_of_lt (hstep (k + 1))) ih
  intro n hn
  cases n with
  | zero => omega
  | succ k => exact hle_succ k

lemma putnam_2001_b5_fixed_zero_of_even_iter_tendsto
    (a : ℝ) (g : ℝ → ℝ) (ha : 0 < a)
    (hF : StrictMono (g^[2]))
    (hg0 : g^[2] 0 = a * g 0)
    (hlim : Tendsto (fun n : ℕ => g^[n] 0) atTop (𝓝 0)) : g 0 = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with htneg | htpos
  · have hyneg : g^[2] 0 < 0 := by
      rw [hg0]
      nlinarith
    have hmono_le := putnam_2001_b5_strictMono_iterate_le_of_apply_lt hF hyneg
    have hev : ∀ᶠ n : ℕ in atTop, g^[n] 0 > (g^[2] 0) / 2 :=
      hlim.eventually (eventually_gt_nhds (by linarith [hyneg]))
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    let m : ℕ := max N 1
    have hmN : N ≤ 2 * m := by dsimp [m]; omega
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hupper : g^[2 * m] 0 > (g^[2] 0) / 2 := hN (2 * m) hmN
    have hlower : g^[2 * m] 0 ≤ g^[2] 0 := by
      have := hmono_le m hm1
      simpa [Function.iterate_mul] using this
    linarith
  · have hypos : 0 < g^[2] 0 := by
      rw [hg0]
      nlinarith
    have hmono_ge := putnam_2001_b5_strictMono_iterate_ge_of_lt_apply hF hypos
    have hev : ∀ᶠ n : ℕ in atTop, g^[n] 0 < (g^[2] 0) / 2 :=
      hlim.eventually (eventually_lt_nhds (by linarith [hypos]))
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    let m : ℕ := max N 1
    have hmN : N ≤ 2 * m := by dsimp [m]; omega
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hupper : g^[2 * m] 0 < (g^[2] 0) / 2 := hN (2 * m) hmN
    have hlower : g^[2] 0 ≤ g^[2 * m] 0 := by
      have := hmono_ge m hm1
      simpa [Function.iterate_mul] using this
    linarith

lemma putnam_2001_b5_anti_iter_sign_pos
    {g : ℝ → ℝ} (hg : StrictAnti g) (h0 : g 0 = 0) {x : ℝ} (hx : 0 < x) :
    (∀ n : ℕ, 0 < g^[2 * n] x) ∧ (∀ n : ℕ, g^[2 * n + 1] x < 0) := by
  have hpair : ∀ n : ℕ, 0 < g^[2 * n] x ∧ g^[2 * n + 1] x < 0 := by
    intro n
    induction n with
    | zero =>
        constructor
        · simpa using hx
        · have := hg hx
          simpa [h0] using this
    | succ n ih =>
        constructor
        · have hneg : g^[2 * n + 1] x < 0 := ih.2
          have hpos : 0 < g (g^[2 * n + 1] x) := by
            have := hg hneg
            simpa [h0] using this
          have hiter : g^[2 * (n + 1)] x = g (g^[2 * n + 1] x) := by
            rw [show 2 * (n + 1) = (2 * n + 1).succ by omega]
            exact Function.iterate_succ_apply' g (2 * n + 1) x
          rwa [hiter]
        · have hpos_even : 0 < g^[2 * (n + 1)] x := by
            have hneg : g^[2 * n + 1] x < 0 := ih.2
            have hpos : 0 < g (g^[2 * n + 1] x) := by
              have := hg hneg
              simpa [h0] using this
            have hiter : g^[2 * (n + 1)] x = g (g^[2 * n + 1] x) := by
              rw [show 2 * (n + 1) = (2 * n + 1).succ by omega]
              exact Function.iterate_succ_apply' g (2 * n + 1) x
            rwa [hiter]
          have hneg : g (g^[2 * (n + 1)] x) < 0 := by
            have := hg hpos_even
            simpa [h0] using this
          have hiter : g^[2 * (n + 1) + 1] x = g (g^[2 * (n + 1)] x) := by
            rw [show 2 * (n + 1) + 1 = (2 * (n + 1)).succ by omega]
            exact Function.iterate_succ_apply' g (2 * (n + 1)) x
          rwa [hiter]
  exact ⟨fun n => (hpair n).1, fun n => (hpair n).2⟩

lemma putnam_2001_b5_anti_iter_sign_neg
    {g : ℝ → ℝ} (hg : StrictAnti g) (h0 : g 0 = 0) {x : ℝ} (hx : x < 0) :
    (∀ n : ℕ, g^[2 * n] x < 0) ∧ (∀ n : ℕ, 0 < g^[2 * n + 1] x) := by
  have hpair : ∀ n : ℕ, g^[2 * n] x < 0 ∧ 0 < g^[2 * n + 1] x := by
    intro n
    induction n with
    | zero =>
        constructor
        · simpa using hx
        · have := hg hx
          simpa [h0] using this
    | succ n ih =>
        constructor
        · have hpos : 0 < g^[2 * n + 1] x := ih.2
          have hneg : g (g^[2 * n + 1] x) < 0 := by
            have := hg hpos
            simpa [h0] using this
          have hiter : g^[2 * (n + 1)] x = g (g^[2 * n + 1] x) := by
            rw [show 2 * (n + 1) = (2 * n + 1).succ by omega]
            exact Function.iterate_succ_apply' g (2 * n + 1) x
          rwa [hiter]
        · have hneg_even : g^[2 * (n + 1)] x < 0 := by
            have hpos : 0 < g^[2 * n + 1] x := ih.2
            have hneg : g (g^[2 * n + 1] x) < 0 := by
              have := hg hpos
              simpa [h0] using this
            have hiter : g^[2 * (n + 1)] x = g (g^[2 * n + 1] x) := by
              rw [show 2 * (n + 1) = (2 * n + 1).succ by omega]
              exact Function.iterate_succ_apply' g (2 * n + 1) x
            rwa [hiter]
          have hpos : 0 < g (g^[2 * (n + 1)] x) := by
            have := hg hneg_even
            simpa [h0] using this
          have hiter : g^[2 * (n + 1) + 1] x = g (g^[2 * (n + 1)] x) := by
            rw [show 2 * (n + 1) + 1 = (2 * (n + 1)).succ by omega]
            exact Function.iterate_succ_apply' g (2 * (n + 1)) x
          rwa [hiter]
  exact ⟨fun n => (hpair n).1, fun n => (hpair n).2⟩

lemma putnam_2001_b5_strictMono_surjective_of_equation
    {a b : ℝ} {g : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (gcont : Continuous g) (hg : ∀ x : ℝ, g (g x) = a * g x + b * x)
    (hmono : StrictMono g) (h0 : g 0 = 0) : Function.Surjective g := by
  intro y
  have hupper : ∃ U : ℝ, y < g U := by
    let xbig : ℝ := (max y 0 + 1) / b
    have hXpos : 0 < xbig := by
      dsimp [xbig]
      exact div_pos (by positivity) hb
    have hgXpos : 0 < g xbig := by
      have := hmono hXpos
      simpa [h0] using this
    refine ⟨g xbig, ?_⟩
    rw [hg xbig]
    have hbX : b * xbig = max y 0 + 1 := by
      dsimp [xbig]
      field_simp [ne_of_gt hb]
    nlinarith [hbX, hgXpos, le_max_left y 0]
  have hlower : ∃ L : ℝ, g L < y := by
    let xsmall : ℝ := -((max (-y) 0 + 1) / b)
    have hXneg : xsmall < 0 := by
      dsimp [xsmall]
      have hpos : 0 < (max (-y) 0 + 1) / b := div_pos (by positivity) hb
      linarith
    have hgXneg : g xsmall < 0 := by
      have := hmono hXneg
      simpa [h0] using this
    refine ⟨g xsmall, ?_⟩
    rw [hg xsmall]
    have hbX : b * xsmall = -(max (-y) 0 + 1) := by
      dsimp [xsmall]
      field_simp [ne_of_gt hb]
    nlinarith [hbX, hgXneg, le_max_left (-y) 0]
  rcases hlower with ⟨L, hL⟩
  rcases hupper with ⟨U, hU⟩
  have hgLU : g L < g U := hL.trans hU
  have hLU : L ≤ U := (hmono.le_iff_le).mp hgLU.le
  have hyIcc : y ∈ Icc (g L) (g U) := ⟨hL.le, hU.le⟩
  rcases intermediate_value_Icc hLU gcont.continuousOn hyIcc with ⟨z, -, hzy⟩
  exact ⟨z, hzy⟩

/--
Let $a$ and $b$ be real numbers in the interval $(0,1/2)$, and let $g$ be a continuous real-valued function such that $g(g(x))=ag(x)+bx$ for all real $x$. Prove that $g(x)=cx$ for some constant $c$.
-/
theorem putnam_2001_b5
(a b : ℝ)
(g : ℝ → ℝ)
(abint : 0 < a ∧ a < 1 / 2 ∧ 0 < b ∧ b < 1 / 2)
(gcont : Continuous g)
(hg : ∀ x : ℝ, g (g x) = a * g x + b * x)
: ∃ c : ℝ, ∀ x : ℝ, g x = c * x :=
by
  classical
  rcases abint with ⟨ha0, ha_half, hb0, hb_half⟩
  let Δ : ℝ := Real.sqrt (a ^ 2 + 4 * b)
  let c : ℝ := (a + Δ) / 2
  let d : ℝ := (a - Δ) / 2
  have hD_nonneg : 0 ≤ a ^ 2 + 4 * b := by nlinarith [sq_nonneg a, hb0]
  have hD_pos : 0 < a ^ 2 + 4 * b := by nlinarith [sq_nonneg a, hb0]
  have hsqrt_sq : Δ ^ 2 = a ^ 2 + 4 * b := by
    dsimp [Δ]
    exact Real.sq_sqrt hD_nonneg
  have ha_lt_sqrt : a < Δ := by
    dsimp [Δ]
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [hb0]
  have hsum : c + d = a := by
    dsimp [c, d, Δ]
    ring
  have hprod : c * d = -b := by
    dsimp [c, d]
    nlinarith [hsqrt_sq]
  have hc_root : c ^ 2 = a * c + b := by nlinarith [hsum, hprod]
  have hd_root : d ^ 2 = a * d + b := by nlinarith [hsum, hprod]
  have hcpos : 0 < c := by
    dsimp [c]
    nlinarith [ha0, Real.sqrt_nonneg (a ^ 2 + 4 * b)]
  have hdneg : d < 0 := by
    dsimp [d]
    linarith [ha_lt_sqrt]
  have hc_ne_d : c ≠ d := ne_of_gt (lt_trans hdneg hcpos)
  have hcne : c ≠ 0 := ne_of_gt hcpos
  have hdne : d ≠ 0 := ne_of_lt hdneg
  have hD_lt : a ^ 2 + 4 * b < (2 - a) ^ 2 := by
    nlinarith [ha_half, hb_half]
  have hsqrt_lt : Δ < 2 - a := by
    dsimp [Δ]
    rw [Real.sqrt_lt' (by linarith [ha_half])]
    exact hD_lt
  have hc_lt_one : c < 1 := by
    dsimp [c]
    linarith [hsqrt_lt]
  have hd_gt_neg_one : -1 < d := by
    dsimp [d]
    linarith [hsqrt_lt, ha0]
  have habs_c : |c| < 1 := by
    rw [abs_of_pos hcpos]
    exact hc_lt_one
  have habs_d : |d| < 1 := by
    exact abs_lt.mpr ⟨hd_gt_neg_one, hdneg.trans zero_lt_one⟩
  have habs_d_lt_c : |d| < c := by
    rw [abs_of_neg hdneg]
    nlinarith [hsum, ha0]
  have hratio : |d / c| < 1 := by
    rw [abs_div, abs_of_pos hcpos]
    exact (div_lt_one hcpos).2 habs_d_lt_c
  have hginj : Function.Injective g := by
    intro x y hxy
    have hcomp : g (g x) = g (g y) := by rw [hxy]
    have heq : a * g x + b * x = a * g y + b * y := by
      rw [← hg x, ← hg y, hcomp]
    have hbxy : b * x = b * y := by nlinarith [heq, hxy]
    exact mul_left_cancel₀ (ne_of_gt hb0) hbxy
  have hrec_iter :
      ∀ x n, g^[n + 2] x = a * (g^[n + 1] x) + b * (g^[n] x) := by
    intro x n
    calc
      g^[n + 2] x = g (g (g^[n] x)) := by
        rw [show n + 2 = (n + 1).succ by omega]
        rw [Function.iterate_succ_apply', show n + 1 = n.succ by omega]
        rw [Function.iterate_succ_apply']
      _ = a * (g^[n + 1] x) + b * (g^[n] x) := by
        rw [hg (g^[n] x)]
        rw [show n + 1 = n.succ by omega]
        rw [Function.iterate_succ_apply']
  have orbit_tendsto_zero : ∀ x : ℝ, Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 0) := by
    intro x
    let u : ℕ → ℝ := fun n => g^[n] x
    have hclosed := putnam_2001_b5_second_order_closed_form
      (a := a) (b := b) (r := c) (s := d) hc_ne_d hc_root hd_root u (hrec_iter x)
    have hlim_form :
        Tendsto
          (fun n : ℕ =>
            ((u 1 - d * u 0) / (c - d)) * c ^ n +
              ((c * u 0 - u 1) / (c - d)) * d ^ n)
          atTop (𝓝 0) := by
      simpa using
        ((tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs_c)).add
          (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs_d)))
    exact hlim_form.congr' (Filter.Eventually.of_forall fun n => (hclosed n).symm)
  rcases gcont.strictMono_of_inj hginj with hmono | hanti
  · have hF : StrictMono (g^[2]) := by
      simpa [Function.iterate_succ, Function.iterate_zero] using hmono.comp hmono
    have h0 : g 0 = 0 := putnam_2001_b5_fixed_zero_of_even_iter_tendsto
      a g ha0 hF (by simpa using hg 0) (orbit_tendsto_zero 0)
    have hsurj : Function.Surjective g :=
      putnam_2001_b5_strictMono_surjective_of_equation ha0 hb0 gcont hg hmono h0
    let invg : ℝ → ℝ := fun y => Classical.choose (hsurj y)
    have hinv_spec : ∀ y : ℝ, g (invg y) = y := by
      intro y
      exact Classical.choose_spec (hsurj y)
    have hinv_g : ∀ x : ℝ, invg (g x) = x := by
      intro x
      apply hginj
      rw [hinv_spec]
    have hinv_pos : ∀ {x : ℝ}, 0 < x → 0 < invg x := by
      intro x hx
      have : g 0 < g (invg x) := by simpa [h0, hinv_spec x] using hx
      exact (hmono.lt_iff_lt).mp this
    have hinv_neg : ∀ {x : ℝ}, x < 0 → invg x < 0 := by
      intro x hx
      have : g (invg x) < g 0 := by simpa [h0, hinv_spec x] using hx
      exact (hmono.lt_iff_lt).mp this
    have hrec_inv :
        ∀ x n, invg^[n + 2] x =
          (-a / b) * (invg^[n + 1] x) + (1 / b) * (invg^[n] x) := by
      intro x n
      let z : ℕ → ℝ := fun n => invg^[n] x
      have hz_succ : ∀ k : ℕ, g (z (k + 1)) = z k := by
        intro k
        change g (invg^[k + 1] x) = invg^[k] x
        rw [show k + 1 = k.succ by omega]
        rw [Function.iterate_succ_apply']
        exact hinv_spec _
      have hmain : z n = a * z (n + 1) + b * z (n + 2) := by
        calc
          z n = g (g (z (n + 2))) := by rw [hz_succ (n + 1), hz_succ n]
          _ = a * g (z (n + 2)) + b * z (n + 2) := hg (z (n + 2))
          _ = a * z (n + 1) + b * z (n + 2) := by rw [hz_succ (n + 1)]
      change z (n + 2) = (-a / b) * z (n + 1) + (1 / b) * z n
      have hb_step : b * z (n + 2) = z n - a * z (n + 1) := by linarith
      field_simp [ne_of_gt hb0]
      linarith
    have hcinv_root : (1 / c) ^ 2 = (-a / b) * (1 / c) + 1 / b := by
      field_simp [ne_of_gt hb0, hcne]
      nlinarith only [hc_root]
    have hdinv_root : (1 / d) ^ 2 = (-a / b) * (1 / d) + 1 / b := by
      field_simp [ne_of_gt hb0, hdne]
      nlinarith only [hd_root]
    have hratio_inv : |(1 / c) / (1 / d)| < 1 := by
      have hquot : (1 / c) / (1 / d) = d / c := by field_simp [hcne, hdne]
      rw [hquot]
      exact hratio
    have hinv_linear_pos : ∀ {y : ℝ}, 0 < y → invg y = (1 / c) * y := by
      intro y hy
      let u : ℕ → ℝ := fun n => invg^[n] y
      have hclosed := putnam_2001_b5_second_order_closed_form
        (a := -a / b) (b := 1 / b) (r := 1 / c) (s := 1 / d)
        (by
          intro h
          have : c = d := by
            field_simp [hcne, hdne] at h
            exact h.symm
          exact hc_ne_d this)
        hcinv_root hdinv_root u (hrec_inv y)
      have hpos : ∀ n : ℕ, 0 < u n := by
        intro n
        induction n with
        | zero => simpa [u] using hy
        | succ n ih =>
            have := hinv_pos ih
            simpa [u, Function.iterate_succ_apply'] using this
      have hBzero := putnam_2001_b5_coeff_neg_root_zero_of_const_pos
        (r := 1 / c) (s := 1 / d)
        (A := (u 1 - (1 / d) * u 0) / ((1 / c) - (1 / d)))
        (B := ((1 / c) * u 0 - u 1) / ((1 / c) - (1 / d)))
        (one_div_neg.mpr hdneg) hratio_inv
        (by intro n; rw [← hclosed n]; exact hpos n)
      have hden : (1 / c) - (1 / d) ≠ 0 := by
        intro h
        have : c = d := by
          field_simp [hcne, hdne] at h
          linarith
        exact hc_ne_d this
      have hnum : (1 / c) * u 0 - u 1 = 0 := by
        have := hBzero
        have hdc : d - c ≠ 0 := by
          intro hdc
          apply hc_ne_d
          linarith
        field_simp [hden, hcne, hdne, hdc] at this
        have hmul : (u 0 - c * u 1) * d = 0 := by simpa using this
        have huc : u 0 - c * u 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hdne
        calc
          (1 / c) * u 0 - u 1 = (u 0 - c * u 1) / c := by
            field_simp [hcne]
          _ = 0 := by rw [huc]; simp
      have hu : u 1 = (1 / c) * u 0 := (sub_eq_zero.mp hnum).symm
      simpa only [u, Function.iterate_one, Function.iterate_zero, id_eq] using hu
    have hinv_linear_neg : ∀ {y : ℝ}, y < 0 → invg y = (1 / c) * y := by
      intro y hy
      let u : ℕ → ℝ := fun n => invg^[n] y
      have hclosed := putnam_2001_b5_second_order_closed_form
        (a := -a / b) (b := 1 / b) (r := 1 / c) (s := 1 / d)
        (by
          intro h
          have : c = d := by
            field_simp [hcne, hdne] at h
            exact h.symm
          exact hc_ne_d this)
        hcinv_root hdinv_root u (hrec_inv y)
      have hneg : ∀ n : ℕ, u n < 0 := by
        intro n
        induction n with
        | zero => simpa [u] using hy
        | succ n ih =>
            have := hinv_neg ih
            simpa [u, Function.iterate_succ_apply'] using this
      have hBzero := putnam_2001_b5_coeff_neg_root_zero_of_const_neg
        (r := 1 / c) (s := 1 / d)
        (A := (u 1 - (1 / d) * u 0) / ((1 / c) - (1 / d)))
        (B := ((1 / c) * u 0 - u 1) / ((1 / c) - (1 / d)))
        (one_div_neg.mpr hdneg) hratio_inv
        (by intro n; rw [← hclosed n]; exact hneg n)
      have hden : (1 / c) - (1 / d) ≠ 0 := by
        intro h
        have : c = d := by
          field_simp [hcne, hdne] at h
          linarith
        exact hc_ne_d this
      have hnum : (1 / c) * u 0 - u 1 = 0 := by
        have := hBzero
        have hdc : d - c ≠ 0 := by
          intro hdc
          apply hc_ne_d
          linarith
        field_simp [hden, hcne, hdne, hdc] at this
        have hmul : (u 0 - c * u 1) * d = 0 := by simpa using this
        have huc : u 0 - c * u 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hdne
        calc
          (1 / c) * u 0 - u 1 = (u 0 - c * u 1) / c := by
            field_simp [hcne]
          _ = 0 := by rw [huc]; simp
      have hu : u 1 = (1 / c) * u 0 := (sub_eq_zero.mp hnum).symm
      simpa only [u, Function.iterate_one, Function.iterate_zero, id_eq] using hu
    refine ⟨c, ?_⟩
    intro x
    rcases lt_trichotomy x 0 with hxneg | hxzero | hxpos
    · have hgxneg : g x < 0 := by
        have := hmono hxneg
        simpa [h0] using this
      have hinv := hinv_linear_neg hgxneg
      rw [hinv_g x] at hinv
      have hcx : c * x = g x := by
        calc
          c * x = c * ((1 / c) * g x) := by
            conv_lhs => rw [hinv]
          _ = g x := by field_simp [hcne]
      exact hcx.symm
    · subst hxzero
      simp [h0]
    · have hgxpos : 0 < g x := by
        have := hmono hxpos
        simpa [h0] using this
      have hinv := hinv_linear_pos hgxpos
      rw [hinv_g x] at hinv
      have hcx : c * x = g x := by
        calc
          c * x = c * ((1 / c) * g x) := by
            conv_lhs => rw [hinv]
          _ = g x := by field_simp [hcne]
      exact hcx.symm
  · have hF : StrictMono (g^[2]) := by
      simpa [Function.iterate_succ, Function.iterate_zero] using hanti.comp hanti
    have h0 : g 0 = 0 := putnam_2001_b5_fixed_zero_of_even_iter_tendsto
      a g ha0 hF (by simpa using hg 0) (orbit_tendsto_zero 0)
    refine ⟨d, ?_⟩
    intro x
    rcases lt_trichotomy x 0 with hxneg | hxzero | hxpos
    · let u : ℕ → ℝ := fun n => g^[n] x
      have hclosed := putnam_2001_b5_second_order_closed_form
        (a := a) (b := b) (r := c) (s := d) hc_ne_d hc_root hd_root u (hrec_iter x)
      have hsign := putnam_2001_b5_anti_iter_sign_neg hanti h0 hxneg
      have hAzero := putnam_2001_b5_coeff_pos_root_zero_of_alternating_neg
        (c := c) (d := d)
        (A := (u 1 - d * u 0) / (c - d))
        (B := (c * u 0 - u 1) / (c - d))
        hcpos hratio
        (by intro n; exact (hclosed (2 * n)) ▸ hsign.1 n)
        (by intro n; exact (hclosed (2 * n + 1)) ▸ hsign.2 n)
      have hden : c - d ≠ 0 := sub_ne_zero.mpr hc_ne_d
      have hnum : u 1 - d * u 0 = 0 := by
        rcases div_eq_zero_iff.mp hAzero with hnum | hzero
        · exact hnum
        · exact False.elim (hden hzero)
      have hu : u 1 = d * u 0 := sub_eq_zero.mp hnum
      simpa only [u, Function.iterate_one, Function.iterate_zero, id_eq] using hu
    · subst hxzero
      simp [h0]
    · let u : ℕ → ℝ := fun n => g^[n] x
      have hclosed := putnam_2001_b5_second_order_closed_form
        (a := a) (b := b) (r := c) (s := d) hc_ne_d hc_root hd_root u (hrec_iter x)
      have hsign := putnam_2001_b5_anti_iter_sign_pos hanti h0 hxpos
      have hAzero := putnam_2001_b5_coeff_pos_root_zero_of_alternating
        (c := c) (d := d)
        (A := (u 1 - d * u 0) / (c - d))
        (B := (c * u 0 - u 1) / (c - d))
        hcpos hratio
        (by intro n; exact (hclosed (2 * n)) ▸ hsign.1 n)
        (by intro n; exact (hclosed (2 * n + 1)) ▸ hsign.2 n)
      have hden : c - d ≠ 0 := sub_ne_zero.mpr hc_ne_d
      have hnum : u 1 - d * u 0 = 0 := by
        rcases div_eq_zero_iff.mp hAzero with hnum | hzero
        · exact hnum
        · exact False.elim (hden hzero)
      have hu : u 1 = d * u 0 := sub_eq_zero.mp hnum
      simpa only [u, Function.iterate_one, Function.iterate_zero, id_eq] using hu
