import Mathlib

open Filter Set Topology

private lemma putnam_2024_b3_root_ne_odd_pi_div_two {x : ℝ}
    (hxpos : 0 < x) (hroot : Real.tan x = x) :
    ∀ k : ℤ, x ≠ (2 * k + 1) * Real.pi / 2 := by
  intro k hk
  have htan0 : Real.tan x = 0 := by
    rw [hk]
    simpa using Real.tan_int_mul_pi_div_two (2 * k + 1)
  linarith

private lemma putnam_2024_b3_tan_nonpos_of_pi_div_two_le_of_le_pi {x : ℝ}
    (hx1 : Real.pi / 2 ≤ x) (hx2 : x ≤ Real.pi) :
    Real.tan x ≤ 0 := by
  by_cases hxleft : x = Real.pi / 2
  · subst x
    simp [Real.tan_pi_div_two]
  by_cases hxright : x = Real.pi
  · subst x
    simp [Real.tan_pi]
  have hxgt : Real.pi / 2 < x := lt_of_le_of_ne hx1 (Ne.symm hxleft)
  have hxlt : x < Real.pi := lt_of_le_of_ne hx2 hxright
  have htanpos :
      0 < Real.tan (Real.pi - x) := by
    apply Real.tan_pos_of_pos_of_lt_pi_div_two
    · linarith
    · linarith
  have htan : Real.tan x = -Real.tan (Real.pi - x) := by
    simpa using Real.tan_pi_sub (Real.pi - x)
  rw [htan]
  linarith

private lemma putnam_2024_b3_first_root_gt_pi {x : ℝ}
    (hxpos : 0 < x) (hroot : Real.tan x = x) :
    Real.pi < x := by
  by_contra hnot
  have hxle : x ≤ Real.pi := le_of_not_gt hnot
  by_cases hxlt : x < Real.pi / 2
  · have hlt := Real.lt_tan hxpos hxlt
    linarith
  · have hxge : Real.pi / 2 ≤ x := le_of_not_gt hxlt
    have hnonpos := putnam_2024_b3_tan_nonpos_of_pi_div_two_le_of_le_pi hxge hxle
    linarith

private lemma putnam_2024_b3_consecutive_gap_gt_pi {a b : ℝ}
    (ha_pos : 0 < a) (ha_root : Real.tan a = a)
    (hb_pos : 0 < b) (hb_root : Real.tan b = b)
    (hab : a < b) :
    a + Real.pi < b := by
  by_contra hnot
  have hb_le : b ≤ a + Real.pi := le_of_not_gt hnot
  let d : ℝ := b - a
  have hdpos : 0 < d := by
    dsimp [d]
    linarith
  have hdle : d ≤ Real.pi := by
    dsimp [d]
    linarith
  have ha_ne := putnam_2024_b3_root_ne_odd_pi_div_two ha_pos ha_root
  have hb_ne := putnam_2024_b3_root_ne_odd_pi_div_two hb_pos hb_root
  have htan_sub := Real.tan_sub' (x := b) (y := a) ⟨hb_ne, ha_ne⟩
  have hdenpos : 0 < 1 + b * a := by nlinarith [ha_pos, hb_pos]
  have hden_gt_one : 1 < 1 + b * a := by nlinarith [ha_pos, hb_pos]
  have htan_eq : Real.tan d = d / (1 + b * a) := by
    dsimp [d]
    rw [htan_sub, hb_root, ha_root]
  have htan_pos : 0 < Real.tan d := by
    rw [htan_eq]
    positivity
  by_cases hdlt : d < Real.pi / 2
  · have hlt := Real.lt_tan hdpos hdlt
    have htan_lt_d : Real.tan d < d := by
      rw [htan_eq]
      rw [div_lt_iff₀ hdenpos]
      nlinarith [hden_gt_one, hdpos]
    linarith
  · have hdge : Real.pi / 2 ≤ d := le_of_not_gt hdlt
    have hnonpos := putnam_2024_b3_tan_nonpos_of_pi_div_two_le_of_le_pi hdge hdle
    linarith

private lemma putnam_2024_b3_gap_fun_continuousOn {a d : ℝ}
    (ha_pos : 0 < a) (hdpi : d < Real.pi / 2) :
    ContinuousOn
      (fun t : ℝ => Real.tan t -
        (Real.pi + t) / (1 + a * (a + Real.pi + t)))
      (Set.Icc 0 d) := by
  have htan_cont : ContinuousOn Real.tan (Set.Icc 0 d) := by
    apply ContinuousOn.mono Real.continuousOn_tan
    intro t ht
    have ht_nonneg : 0 ≤ t := ht.1
    have htlt : t < Real.pi / 2 := lt_of_le_of_lt ht.2 hdpi
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht_nonneg], htlt⟩
    simpa using hcos.ne'
  have hrat_cont :
      ContinuousOn
        (fun t : ℝ => (Real.pi + t) / (1 + a * (a + Real.pi + t)))
        (Set.Icc 0 d) := by
    apply ContinuousOn.div
    · exact continuousOn_const.add continuousOn_id
    · exact continuousOn_const.add
        (continuousOn_const.mul
          ((continuousOn_const.add continuousOn_const).add continuousOn_id))
    · intro t ht
      have ht_nonneg : 0 ≤ t := ht.1
      have hpos : 0 < 1 + a * (a + Real.pi + t) := by
        nlinarith [ha_pos, Real.pi_pos, ht_nonneg]
      exact ne_of_gt hpos
  exact htan_cont.sub hrat_cont

private lemma putnam_2024_b3_exists_next_root {a : ℝ}
    (ha_pos : 0 < a) (ha_root : Real.tan a = a) :
    ∃ c : ℝ, c ∈ Set.Ioo (a + Real.pi) (a + Real.pi + Real.pi / 2) ∧
      Real.tan c = c := by
  have hhalf_pos : 0 < Real.pi / 2 := by positivity
  have hevent :
      ∀ᶠ d : ℝ in 𝓝[<] (Real.pi / 2),
        (3 * Real.pi / 2 < Real.tan d) ∧ d ∈ Set.Ioo 0 (Real.pi / 2) :=
    (Real.tendsto_tan_pi_div_two.eventually_gt_atTop (3 * Real.pi / 2)).and
      (Ioo_mem_nhdsLT hhalf_pos)
  rcases hevent.exists with ⟨d, hd_tan, hdmem⟩
  have hd0 : 0 < d := hdmem.1
  have hdpi : d < Real.pi / 2 := hdmem.2
  let F : ℝ → ℝ :=
    fun t => Real.tan t - (Real.pi + t) / (1 + a * (a + Real.pi + t))
  have hF0 : F 0 < 0 := by
    dsimp [F]
    have hdenpos : 0 < 1 + a * (a + Real.pi + 0) := by
      nlinarith [ha_pos, Real.pi_pos]
    have hfracpos : 0 < Real.pi / (1 + a * (a + Real.pi + 0)) := by positivity
    rw [Real.tan_zero]
    simpa using (neg_lt_zero.mpr hfracpos)
  have hFd : 0 < F d := by
    dsimp [F]
    have hdenpos : 0 < 1 + a * (a + Real.pi + d) := by
      nlinarith [ha_pos, Real.pi_pos, hd0]
    have hfrac_lt : (Real.pi + d) / (1 + a * (a + Real.pi + d)) <
        3 * Real.pi / 2 := by
      rw [div_lt_iff₀ hdenpos]
      have hnum_lt : Real.pi + d < 3 * Real.pi / 2 := by linarith
      have hden_ge_one : 1 ≤ 1 + a * (a + Real.pi + d) := by
        nlinarith [ha_pos, Real.pi_pos, hd0]
      nlinarith [Real.pi_pos, hnum_lt, hden_ge_one]
    linarith
  have hcont : ContinuousOn F (Set.Icc 0 d) :=
    putnam_2024_b3_gap_fun_continuousOn ha_pos hdpi
  have hzero_mem : (0 : ℝ) ∈ Set.Ioo (F 0) (F d) := ⟨hF0, hFd⟩
  rcases intermediate_value_Ioo hd0.le hcont hzero_mem with ⟨z, hzmem, hzF⟩
  have hz0 : 0 < z := hzmem.1
  have hzd : z < d := hzmem.2
  have hzpi : z < Real.pi / 2 := lt_trans hzd hdpi
  have htan_z :
      Real.tan z = (Real.pi + z) / (1 + a * (a + Real.pi + z)) := by
    dsimp [F] at hzF
    linarith
  refine ⟨a + Real.pi + z, ⟨by linarith, by linarith⟩, ?_⟩
  have ha_ne := putnam_2024_b3_root_ne_odd_pi_div_two ha_pos ha_root
  have hz_ne : ∀ k : ℤ, z ≠ (2 * k + 1) * Real.pi / 2 := by
    have hcos : 0 < Real.cos z :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hzpi⟩
    exact Real.cos_ne_zero_iff.mp hcos.ne'
  have htan_add := Real.tan_add' (x := a) (y := z) ⟨ha_ne, hz_ne⟩
  calc
    Real.tan (a + Real.pi + z)
        = Real.tan (a + z) := by
            rw [show a + Real.pi + z = (a + z) + Real.pi by ring]
            exact Real.tan_add_pi (a + z)
    _ = (Real.tan a + Real.tan z) / (1 - Real.tan a * Real.tan z) := htan_add
    _ = a + Real.pi + z := by
      rw [ha_root, htan_z]
      have hDpos : 0 < 1 + a * (a + Real.pi + z) := by
        nlinarith [ha_pos, Real.pi_pos, hz0]
      have hsqpos : 0 < 1 + a ^ 2 := by nlinarith [sq_nonneg a]
      have hden_eq :
          1 - a * ((Real.pi + z) / (1 + a * (a + Real.pi + z))) =
            (1 + a ^ 2) / (1 + a * (a + Real.pi + z)) := by
        field_simp [ne_of_gt hDpos]
        ring
      have hden_ne :
          1 - a * ((Real.pi + z) / (1 + a * (a + Real.pi + z))) ≠ 0 := by
        rw [hden_eq]
        positivity
      rw [hden_eq]
      field_simp [ne_of_gt hDpos, ne_of_gt hsqpos]
      ring

private lemma putnam_2024_b3_lower_bound
    (r : ℕ+ → ℝ)
    (hrmono : StrictMono r)
    (hroots : ∀ n,
        0 < r n ∧
        Real.tan (r n) = r n ∧
        ∀ x, x ∈ Set.Ioo (r n) (r (n + 1)) → Real.tan x ≠ x) :
    ∀ n : ℕ+, (n : ℝ) * Real.pi < r n := by
  intro n
  induction n using PNat.recOn with
  | one =>
      have h1 := hroots 1
      simpa using putnam_2024_b3_first_root_gt_pi h1.1 h1.2.1
  | succ n ih =>
      have hnlt : n < n + 1 := by
        rw [← PNat.coe_lt_coe]
        simp [PNat.add_coe]
      have hstep := putnam_2024_b3_consecutive_gap_gt_pi
        (hroots n).1 (hroots n).2.1 (hroots (n + 1)).1 (hroots (n + 1)).2.1
        (hrmono hnlt)
      have hcast : ((n + 1 : ℕ+) : ℝ) * Real.pi = (n : ℝ) * Real.pi + Real.pi := by
        norm_num [PNat.add_coe]
        ring
      rw [hcast]
      linarith

/--
Let $r_n$ be the $n$th smallest positive solution to $\tan x = x$ where the argument of tangent is in radians.
Prove that
$$0 < r_{n+1} - r_n - \pi < \frac{1}{(n^2+n)\pi}$$
for $n \geq 1$.
-/
theorem putnam_2024_b3
    (r : ℕ+ → ℝ)
    (r_def : StrictMono r ∧
      (∀ x ∈ Set.Ioo 0 (r 1), Real.tan x ≠ x) ∧ ∀ n,
        0 < r n ∧
        Real.tan (r n) = r n ∧
        ∀ x, x ∈ Set.Ioo (r n) (r (n + 1)) → Real.tan x ≠ x)
    (n : ℕ+) :
    r (n + 1) - r n - Real.pi ∈ Set.Ioo (0 : ℝ) (1 / ((n ^ 2 + n) * Real.pi)) :=
by
  rcases r_def with ⟨hrmono, _hbefore, hroots⟩
  let a : ℝ := r n
  let b : ℝ := r (n + 1)
  let δ : ℝ := b - a - Real.pi
  have hnlt : n < n + 1 := by
    rw [← PNat.coe_lt_coe]
    simp [PNat.add_coe]
  have ha_pos : 0 < a := (hroots n).1
  have ha_root : Real.tan a = a := (hroots n).2.1
  have hb_pos : 0 < b := (hroots (n + 1)).1
  have hb_root : Real.tan b = b := (hroots (n + 1)).2.1
  have hab : a < b := hrmono hnlt
  have hgap_gt :
      a + Real.pi < b :=
    putnam_2024_b3_consecutive_gap_gt_pi ha_pos ha_root hb_pos hb_root hab
  have hδpos : 0 < δ := by
    dsimp [δ]
    linarith
  rcases putnam_2024_b3_exists_next_root ha_pos ha_root with ⟨c, hcint, hcroot⟩
  have hb_le_c : b ≤ c := by
    by_contra hnot
    have hcb : c < b := lt_of_not_ge hnot
    have hac : a < c := by linarith [hcint.1, Real.pi_pos]
    have hc_between : c ∈ Set.Ioo a b := ⟨hac, hcb⟩
    exact (hroots n).2.2 c hc_between hcroot
  have hδlt : δ < Real.pi / 2 := by
    dsimp [δ]
    linarith [hb_le_c, hcint.2]
  have ha_ne := putnam_2024_b3_root_ne_odd_pi_div_two ha_pos ha_root
  have hb_ne := putnam_2024_b3_root_ne_odd_pi_div_two hb_pos hb_root
  have htan_sub := Real.tan_sub' (x := b) (y := a) ⟨hb_ne, ha_ne⟩
  have htanδ :
      Real.tan δ = (Real.pi + δ) / (1 + b * a) := by
    have hbsub : b - a = δ + Real.pi := by
      dsimp [δ]
      ring
    have hbsub' : b - a = Real.pi + δ := by
      dsimp [δ]
      ring
    have htan_sub_delta :
        Real.tan (δ + Real.pi) = (b - a) / (1 + b * a) := by
      simpa [hbsub, hb_root, ha_root] using htan_sub
    have htan_delta :
        Real.tan δ = (b - a) / (1 + b * a) := by
      simpa [Real.tan_add_pi] using htan_sub_delta
    simpa [hbsub'] using htan_delta
  have hdenpos : 0 < 1 + b * a := by nlinarith [ha_pos, hb_pos]
  have htan_gt := Real.lt_tan hδpos hδlt
  have hδab_lt_pi : δ * (a * b) < Real.pi := by
    have hmul : δ * (1 + b * a) < Real.pi + δ := by
      rw [htanδ] at htan_gt
      exact (lt_div_iff₀ hdenpos).mp htan_gt
    nlinarith
  have hlower := putnam_2024_b3_lower_bound r hrmono hroots
  have hna : (n : ℝ) * Real.pi < a := by
    simpa [a] using hlower n
  have hnb : ((n : ℝ) + 1) * Real.pi < b := by
    have h := hlower (n + 1)
    have hcast : ((n + 1 : ℕ+) : ℝ) * Real.pi = ((n : ℝ) + 1) * Real.pi := by
      norm_num [PNat.add_coe]
    simpa [b, hcast] using h
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast PNat.pos n
  have hprod_lower :
      (((n : ℝ) * Real.pi) * (((n : ℝ) + 1) * Real.pi)) < a * b := by
    exact mul_lt_mul'' hna hnb (by positivity) (by positivity)
  let N : ℝ := (n : ℝ) ^ 2 + (n : ℝ)
  have hNpos : 0 < N := by
    dsimp [N]
    nlinarith [hnpos]
  have hNpi_pos : 0 < N * Real.pi := mul_pos hNpos Real.pi_pos
  have hNpi2_lt : N * Real.pi ^ 2 < a * b := by
    dsimp [N]
    nlinarith [hprod_lower]
  have hδNpi2_lt : δ * (N * Real.pi ^ 2) < Real.pi := by
    calc
      δ * (N * Real.pi ^ 2) < δ * (a * b) :=
        mul_lt_mul_of_pos_left hNpi2_lt hδpos
      _ = δ * (a * b) := rfl
      _ < Real.pi := hδab_lt_pi
  have hδNpi_lt_one : δ * (N * Real.pi) < 1 := by
    have hmul : (δ * (N * Real.pi)) * Real.pi < 1 * Real.pi := by
      nlinarith [hδNpi2_lt]
    exact lt_of_mul_lt_mul_right hmul Real.pi_pos.le
  have hupperN : δ < 1 / (N * Real.pi) := by
    rw [lt_div_iff₀ hNpi_pos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hδNpi_lt_one
  constructor
  · simpa [δ, a, b] using hδpos
  · have hcastN :
        ((n ^ 2 + n : ℕ+) : ℝ) = N := by
      dsimp [N]
      norm_num [PNat.add_coe, pow_two]
    simpa [δ, a, b, hcastN] using hupperN
