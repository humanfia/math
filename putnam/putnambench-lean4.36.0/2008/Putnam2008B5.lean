import Mathlib

open Filter Topology Set Nat

abbrev putnam_2008_b5_solution : Set (ℝ → ℝ) :=
  {fun (x : ℝ) => x + n | n : ℤ} ∪ {fun (x : ℝ) => -x + n | n : ℤ}
-- {fun (x : ℝ) => x + n | n : ℤ} ∪ {fun (x : ℝ) => -x + n | n : ℤ}

private lemma rat_den_step (q : ℚ) (n : ℕ) :
    (q + (1 : ℚ) / (q.den * (q.den * (n + 1)) : ℕ)).den =
      q.den * (q.den * (n + 1)) := by
  let k : ℕ := q.den * (n + 1)
  let D : ℕ := q.den * k
  have hkpos : 0 < k := Nat.mul_pos q.den_pos (Nat.succ_pos n)
  have hDpos_nat : 0 < D := Nat.mul_pos q.den_pos hkpos
  have hDpos_int : 0 < (D : ℤ) := by exact_mod_cast hDpos_nat
  have hqeq : q + (1 : ℚ) / (D : ℕ) = ((q.num * (k : ℤ) + 1 : ℤ) : ℚ) / (D : ℤ) := by
    nth_rewrite 1 [← Rat.num_div_den q]
    have hbne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hkne : (k : ℚ) ≠ 0 := by exact_mod_cast hkpos.ne'
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos_nat.ne'
    field_simp [D, k]
    norm_num [D, k]
    ring_nf
  have hcopk_int : IsCoprime (q.num * (k : ℤ) + 1) (k : ℤ) := by
    simpa [mul_comm, add_comm, add_left_comm, add_assoc] using
      (isCoprime_one_left (x := (k : ℤ))).mul_add_right_left q.num
  have hcopb_int : IsCoprime (q.num * (k : ℤ) + 1) (q.den : ℤ) := by
    have h0 : IsCoprime ((1 : ℤ) + (q.num * (n + 1 : ℕ) : ℤ) * (q.den : ℤ)) (q.den : ℤ) :=
      (isCoprime_one_left (x := (q.den : ℤ))).add_mul_right_left (q.num * (n + 1 : ℕ) : ℤ)
    convert h0 using 1
    · simp [k]
      ring
  have hcopD_int : IsCoprime (q.num * (k : ℤ) + 1) (D : ℤ) := by
    have := hcopb_int.mul_right hcopk_int
    simpa [D, Int.natCast_mul] using this
  have hcopD_nat : Nat.Coprime (q.num * (k : ℤ) + 1).natAbs (D : ℤ).natAbs :=
    Int.isCoprime_iff_nat_coprime.mp hcopD_int
  rw [show q.den * (q.den * (n + 1)) = D by rfl]
  rw [show q + (1 : ℚ) / (q.den * (q.den * (n + 1)) : ℕ) = q + (1 : ℚ) / (D : ℕ) by rfl]
  calc
    (q + (1 : ℚ) / (D : ℕ)).den = (((q.num * (k : ℤ) + 1 : ℤ) : ℚ) / (D : ℤ)).den := by rw [hqeq]
    _ = D := by
      simpa [Int.natAbs_natCast] using
        (Rat.den_div_eq_of_coprime (a := q.num * (k : ℤ) + 1) (b := (D : ℤ)) hDpos_int hcopD_nat)

private lemma rat_scaled_diff_int (r s : ℚ) (b k D : ℕ)
    (hb : b ≠ 0) (hk : k ≠ 0) (hD : D = b * k) (hr : r.den = b) (hs : s.den = D) :
    ∃ z : ℤ, (D : ℝ) * ((s : ℝ) - (r : ℝ)) = z := by
  refine ⟨s.num - r.num * (k : ℤ), ?_⟩
  rw [Rat.cast_def (K := ℝ) s, Rat.cast_def (K := ℝ) r]
  rw [hs, hr, hD]
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp [hbR, hkR]
  norm_num [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

private lemma step_slope_int (f : ℝ → ℝ)
    (hden : ∀ q : ℚ, ∃ p : ℚ, p = f q ∧ p.den = q.den)
    (q : ℚ) (n : ℕ) :
    ∃ z : ℤ,
      (((1 : ℝ) / (q.den * (q.den * (n + 1)) : ℕ))⁻¹ *
        (f ((q : ℝ) + (1 : ℝ) / (q.den * (q.den * (n + 1)) : ℕ)) - f (q : ℝ))) = z := by
  let k : ℕ := q.den * (n + 1)
  let D : ℕ := q.den * k
  have hkpos : 0 < k := Nat.mul_pos q.den_pos (Nat.succ_pos n)
  have hkne : k ≠ 0 := hkpos.ne'
  have hDpos : 0 < D := Nat.mul_pos q.den_pos hkpos
  have hDne : D ≠ 0 := hDpos.ne'
  obtain ⟨p0, hp0, hp0den⟩ := hden q
  obtain ⟨p1, hp1, hp1den⟩ := hden (q + (1 : ℚ) / (D : ℕ))
  have hden1 : p1.den = D := by
    rw [hp1den]
    exact rat_den_step q n
  obtain ⟨z, hz⟩ := rat_scaled_diff_int p0 p1 q.den k D q.den_nz hkne rfl hp0den hden1
  refine ⟨z, ?_⟩
  have hcast_step : ((q + (1 : ℚ) / (D : ℕ) : ℚ) : ℝ) = (q : ℝ) + (1 : ℝ) / (D : ℕ) := by
    norm_num
  have hDneR : (D : ℝ) ≠ 0 := by exact_mod_cast hDne
  rw [show q.den * (q.den * (n + 1)) = D by rfl]
  rw [← hp0]
  rw [← hcast_step, ← hp1]
  calc
    ((1 : ℝ) / (D : ℕ))⁻¹ * ((p1 : ℝ) - (p0 : ℝ)) = (D : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) := by
      field_simp [hDneR]
    _ = z := hz

private lemma tendsto_rat_step (b : ℕ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (1 : ℝ) / (b * (b * (n + 1)) : ℕ)) atTop (𝓝[>] (0 : ℝ)) := by
  have hb2pos : 0 < ((b * b : ℕ) : ℝ) := by positivity
  have hbase : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun n : ℕ => ((b * (b * (n + 1)) : ℕ) : ℝ)) atTop atTop := by
    convert hbase.const_mul_atTop hb2pos using 1
    · ext n
      norm_num [Nat.mul_assoc, mul_assoc]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · convert hden.inv_tendsto_atTop using 1
    ext n
    simp [one_div]
  · exact Eventually.of_forall fun n => by
      have hpos : 0 < (b * (b * (n + 1)) : ℕ) := Nat.mul_pos hb (Nat.mul_pos hb (Nat.succ_pos n))
      show 0 < (1 : ℝ) / (b * (b * (n + 1)) : ℕ)
      exact div_pos zero_lt_one (by exact_mod_cast hpos)

private lemma deriv_rat_int (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hden : ∀ q : ℚ, ∃ p : ℚ, p = f q ∧ p.den = q.den) (q : ℚ) :
    deriv f (q : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have hder := ((hf.differentiable_one (q : ℝ)).hasDerivAt).tendsto_slope_zero_right
  have hseq := tendsto_rat_step q.den q.den_pos
  have hlim := hder.comp hseq
  exact Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hlim <|
    Eventually.of_forall fun n => by
      rcases step_slope_int f hden q n with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      simpa [Function.comp_def, smul_eq_mul] using hz.symm

private lemma int_cast_ne_add_half (z m : ℤ) : ((z : ℝ) ≠ (m : ℝ) + (1 : ℝ) / 2) := by
  intro h
  have h2 : ((2 * z : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
    norm_num
    linarith
  have h2int : 2 * z = 2 * m + 1 := by exact_mod_cast h2
  omega

private lemma deriv_const_of_int (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hint : ∀ x : ℝ, deriv f x ∈ Set.range (Int.cast : ℤ → ℝ)) :
    ∃ m : ℤ, ∀ x : ℝ, deriv f x = (m : ℝ) := by
  obtain ⟨m, hm⟩ := hint 0
  refine ⟨m, fun x => ?_⟩
  obtain ⟨z, hz⟩ := hint x
  by_contra hne
  have hne_zm : z ≠ m := by
    intro hzm
    apply hne
    rw [← hz, hzm]
  rcases lt_or_gt_of_ne hne_zm with h_z_lt_m | h_m_lt_z
  · let y : ℝ := (z : ℝ) + (1 : ℝ) / 2
    have hyIcc : y ∈ Set.Icc (deriv f x) (deriv f 0) := by
      rw [← hz, ← hm]
      constructor
      · dsimp [y]
        norm_num
      · dsimp [y]
        have hzm1 : z + 1 ≤ m := Int.lt_iff_add_one_le.mp h_z_lt_m
        have hcast : ((z + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzm1
        norm_num at hcast ⊢
        linarith
    rcases intermediate_value_univ x 0 (hf.continuous_deriv_one) hyIcc with ⟨c, hc⟩
    obtain ⟨zc, hzc⟩ := hint c
    have : ((zc : ℝ) = y) := by rw [hzc, hc]
    exact int_cast_ne_add_half zc z this
  · let y : ℝ := (m : ℝ) + (1 : ℝ) / 2
    have hyIcc : y ∈ Set.Icc (deriv f 0) (deriv f x) := by
      rw [← hm, ← hz]
      constructor
      · dsimp [y]
        norm_num
      · dsimp [y]
        have hmz1 : m + 1 ≤ z := Int.lt_iff_add_one_le.mp h_m_lt_z
        have hcast : ((m + 1 : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hmz1
        norm_num at hcast ⊢
        linarith
    rcases intermediate_value_univ 0 x (hf.continuous_deriv_one) hyIcc with ⟨c, hc⟩
    obtain ⟨zc, hzc⟩ := hint c
    have : ((zc : ℝ) = y) := by rw [hzc, hc]
    exact int_cast_ne_add_half zc m this

private lemma affine_den_slope_pm_one (f : ℝ → ℝ) (m n : ℤ)
    (hlin : ∀ x : ℝ, f x = (m : ℝ) * x + (n : ℝ))
    (hden : ∀ q : ℚ, ∃ p : ℚ, p = f q ∧ p.den = q.den) :
    m = 1 ∨ m = -1 := by
  by_contra hnot
  push_neg at hnot
  by_cases hm0 : m = 0
  · let q : ℚ := (1 : ℚ) / 2
    obtain ⟨p, hp, hpden⟩ := hden q
    have hp_eq : p = (n : ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [hp, hlin (q : ℝ), hm0]
      norm_num
    have hpden1 : p.den = 1 := by rw [hp_eq, Rat.den_intCast]
    have hqden : q.den = 2 := by norm_num [q]
    omega
  · let N : ℕ := m.natAbs
    have hNpos : 0 < N := Int.natAbs_pos.mpr hm0
    have hNne1 : N ≠ 1 := by
      intro hN1
      have hm_cases : m = 1 ∨ m = -1 := by
        simpa [N] using (Int.natAbs_eq_iff.mp hN1 : m = (1 : ℤ) ∨ m = -(1 : ℤ))
      exact hm_cases.elim hnot.1 hnot.2
    let q : ℚ := (1 : ℚ) / (N : ℕ)
    obtain ⟨p, hp, hpden⟩ := hden q
    have hqden : q.den = N := by
      simpa [q, one_div] using Rat.inv_natCast_den_of_pos hNpos
    have hqcast : (q : ℝ) = (1 : ℝ) / (N : ℕ) := by norm_num [q]
    rcases Int.natAbs_eq m with hmpos | hmneg
    · have hp_eq : p = ((n + 1 : ℤ) : ℚ) := by
        apply Rat.cast_injective (α := ℝ)
        rw [hp, hlin (q : ℝ), hmpos, hqcast]
        have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
        field_simp [hNR]
        simp [N, Int.cast_add]
        ring
      have hpden1 : p.den = 1 := by rw [hp_eq, Rat.den_intCast]
      have : (1 : ℕ) = N := by simpa [hpden1, hqden] using hpden
      omega
    · have hp_eq : p = ((n - 1 : ℤ) : ℚ) := by
        apply Rat.cast_injective (α := ℝ)
        rw [hp, hlin (q : ℝ), hmneg, hqcast]
        have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
        field_simp [hNR]
        simp [N, Int.cast_sub]
        ring
      have hpden1 : p.den = 1 := by rw [hp_eq, Rat.den_intCast]
      have : (1 : ℕ) = N := by simpa [hpden1, hqden] using hpden
      omega

/--
Find all continuously differentiable functions f : \mathbb{R} \to \mathbb{R} such that for every rational number $q$, the number $f(q)$ is rational and has the same denominator as $q$.
-/
theorem putnam_2008_b5
(fqsat : (ℝ → ℝ) → ℚ → Prop)
(hfqsat : ∀ f q, fqsat f q ↔ ContDiff ℝ 1 f ∧ (∃ p : ℚ, p = f q ∧ p.den = q.den))
: ∀ f : (ℝ → ℝ), (∀ q : ℚ, fqsat f q) ↔ f ∈ putnam_2008_b5_solution :=
by
  intro f
  constructor
  · intro hf_all
    have hprop : ∀ q : ℚ, ContDiff ℝ 1 f ∧ (∃ p : ℚ, p = f q ∧ p.den = q.den) := by
      intro q
      exact (hfqsat f q).mp (hf_all q)
    have hfcont : ContDiff ℝ 1 f := (hprop 0).1
    have hden : ∀ q : ℚ, ∃ p : ℚ, p = f q ∧ p.den = q.den := fun q => (hprop q).2
    have hint_rat : ∀ q : ℚ, deriv f (q : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) :=
      deriv_rat_int f hfcont hden
    have hint_all : ∀ x : ℝ, deriv f x ∈ Set.range (Int.cast : ℤ → ℝ) := by
      intro x
      obtain ⟨u, _hu_mono, _hu_lt, hu_lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
      have hlim := (hfcont.continuous_deriv_one.tendsto x).comp hu_lim
      exact Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hlim <|
        Eventually.of_forall fun n => hint_rat (u n)
    obtain ⟨m, hderiv_const⟩ := deriv_const_of_int f hfcont hint_all
    let g : ℝ → ℝ := fun x => f x - (m : ℝ) * x
    have hdiff_g : Differentiable ℝ g := by
      dsimp [g]
      fun_prop
    have hderiv_g : ∀ x : ℝ, deriv g x = 0 := by
      intro x
      dsimp [g]
      have hsub : deriv (fun y : ℝ => f y - (m : ℝ) * y) x =
          deriv f x - deriv (fun y : ℝ => (m : ℝ) * y) x := by
        simpa [Pi.sub_apply] using
          (deriv_fun_sub (f := f) (g := fun y : ℝ => (m : ℝ) * y) (x := x)
            (hfcont.differentiable_one x) (by fun_prop))
      rw [hsub, hderiv_const x]
      have hid : deriv (fun y : ℝ => (m : ℝ) * y) x = (m : ℝ) := by
        simpa using (deriv_const_mul (c := (m : ℝ)) (x := x) (d := fun y : ℝ => y) differentiableAt_id)
      rw [hid]
      ring
    have hlin0 : ∀ x : ℝ, f x = (m : ℝ) * x + f 0 := by
      intro x
      have hc := is_const_of_deriv_eq_zero hdiff_g hderiv_g x 0
      dsimp [g] at hc
      linarith
    obtain ⟨p0, hp0, hp0den⟩ := hden 0
    have hp0int : p0 = (p0.num : ℚ) := by
      exact ((Rat.den_eq_one_iff p0).mp (by simpa using hp0den)).symm
    let n : ℤ := p0.num
    have hf0int : f 0 = (n : ℝ) := by
      have hp0' : (p0 : ℝ) = f 0 := by simpa using hp0
      rw [← hp0', hp0int]
      norm_num [n]
    have hlin : ∀ x : ℝ, f x = (m : ℝ) * x + (n : ℝ) := by
      intro x
      rw [hlin0 x, hf0int]
    have hm_pm : m = 1 ∨ m = -1 := affine_den_slope_pm_one f m n hlin hden
    rcases hm_pm with hm | hm
    · left
      refine ⟨n, ?_⟩
      ext x
      rw [hlin x, hm]
      ring
    · right
      refine ⟨n, ?_⟩
      ext x
      rw [hlin x, hm]
      ring
  · intro hf_mem q
    rw [hfqsat]
    rcases hf_mem with hf_mem | hf_mem
    · rcases hf_mem with ⟨z, rfl⟩
      constructor
      · fun_prop
      · refine ⟨q + z, ?_, ?_⟩
        · norm_num
        · exact Rat.add_intCast_den q z
    · rcases hf_mem with ⟨z, rfl⟩
      constructor
      · fun_prop
      · refine ⟨z - q, ?_, ?_⟩
        · norm_num
          ring
        · exact Rat.intCast_sub_den z q
