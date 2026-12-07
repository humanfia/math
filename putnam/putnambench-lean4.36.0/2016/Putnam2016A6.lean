import Mathlib

open Polynomial Filter Topology Real Set Nat List
open MeasureTheory

private noncomputable def putnam_2016_a6_cubicAntiderivative
    (P : Polynomial ℝ) : Polynomial ℝ :=
  monomial 1 (P.coeff 0) +
  monomial 2 (P.coeff 1 / 2) +
  monomial 3 (P.coeff 2 / 3) +
  monomial 4 (P.coeff 3 / 4)

private noncomputable def putnam_2016_a6_cubicTrunc
    (P : Polynomial ℝ) : Polynomial ℝ :=
  monomial 0 (P.coeff 0) +
  monomial 1 (P.coeff 1) +
  monomial 2 (P.coeff 2) +
  monomial 3 (P.coeff 3)

private lemma putnam_2016_a6_cubicAntiderivative_derivative
    (P : Polynomial ℝ) :
    (putnam_2016_a6_cubicAntiderivative P).derivative =
      putnam_2016_a6_cubicTrunc P := by
  ext n
  simp [putnam_2016_a6_cubicAntiderivative, putnam_2016_a6_cubicTrunc,
    coeff_add, coeff_monomial, Finsupp.single_apply]
  split_ifs <;> first | ring | omega

private lemma putnam_2016_a6_cubicTrunc_eq_self
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ)) :
    putnam_2016_a6_cubicTrunc P = P := by
  ext n
  by_cases hnle : n ≤ 3
  · interval_cases n <;>
      simp [putnam_2016_a6_cubicTrunc, coeff_add, coeff_monomial]
  · have hnlt : (3 : WithBot ℕ) < (n : WithBot ℕ) := by
      exact_mod_cast (Nat.lt_of_not_ge hnle)
    have hz := (Polynomial.degree_le_iff_coeff_zero P (3 : WithBot ℕ)).1 hdeg n hnlt
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : 2 ≠ n := by omega
    have h3 : 3 ≠ n := by omega
    simp [putnam_2016_a6_cubicTrunc, coeff_add, coeff_monomial, coeff_C,
      hz, h0, h1, h2, h3]

private lemma putnam_2016_a6_cubic_integral_zero_one
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ)) :
    ∫ x in (0 : ℝ)..1, P.eval x =
      (putnam_2016_a6_cubicAntiderivative P).eval 1 -
        (putnam_2016_a6_cubicAntiderivative P).eval 0 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun y : ℝ => (putnam_2016_a6_cubicAntiderivative P).eval y)
        (P.eval x) x := by
    intro x _hx
    have h := (putnam_2016_a6_cubicAntiderivative P).hasDerivAt x
    convert h using 1
    rw [putnam_2016_a6_cubicAntiderivative_derivative,
      putnam_2016_a6_cubicTrunc_eq_self P hdeg]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Polynomial.continuous P).intervalIntegrable 0 1)

private lemma putnam_2016_a6_cubic_simpson
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ)) :
    ∫ x in (0 : ℝ)..1, P.eval x =
      (P.eval 0 + 4 * P.eval ((1 : ℝ) / 2) + P.eval 1) / 6 := by
  rw [putnam_2016_a6_cubic_integral_zero_one P hdeg]
  have htr := putnam_2016_a6_cubicTrunc_eq_self P hdeg
  have h0 := congrArg (fun Q : Polynomial ℝ => Q.eval (0 : ℝ)) htr
  have hhalf := congrArg (fun Q : Polynomial ℝ => Q.eval ((1 : ℝ) / 2)) htr
  have h1 := congrArg (fun Q : Polynomial ℝ => Q.eval (1 : ℝ)) htr
  simp [putnam_2016_a6_cubicTrunc, putnam_2016_a6_cubicAntiderivative,
    eval_add, eval_monomial] at h0 hhalf h1 ⊢
  linarith

private lemma putnam_2016_a6_affine_comp_degree_le_three
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ)) (a c : ℝ) :
    (P.comp (C a + C c * X)).degree ≤ (3 : WithBot ℕ) := by
  apply Polynomial.natDegree_le_iff_degree_le.mp
  have hPnat : P.natDegree ≤ 3 := Polynomial.natDegree_le_iff_degree_le.mpr hdeg
  have hlinDeg : (C a + C c * X : Polynomial ℝ).degree ≤ (1 : WithBot ℕ) := by
    exact (degree_add_le _ _).trans
      (max_le (degree_C_le.trans (by norm_num)) (degree_C_mul_X_le c))
  have hlinnat : (C a + C c * X : Polynomial ℝ).natDegree ≤ 1 :=
    Polynomial.natDegree_le_iff_degree_le.mpr hlinDeg
  have hmul :
      P.natDegree * (C a + C c * X : Polynomial ℝ).natDegree ≤ 3 * 1 :=
    Nat.mul_le_mul hPnat hlinnat
  exact (Polynomial.natDegree_comp_le.trans hmul).trans (by norm_num)

private lemma putnam_2016_a6_cubic_interval_simpson
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ))
    {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, P.eval x =
      (b - a) * (P.eval a + 4 * P.eval ((a + b) / 2) + P.eval b) / 6 := by
  by_cases hEq : b = a
  · subst b
    simp
  · have hcpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hEq))
    let Q : Polynomial ℝ := P.comp (C a + C (b - a) * X)
    have hQdeg : Q.degree ≤ (3 : WithBot ℕ) :=
      putnam_2016_a6_affine_comp_degree_le_three P hdeg a (b - a)
    have hsim := putnam_2016_a6_cubic_simpson Q hQdeg
    have hcne : b - a ≠ 0 := ne_of_gt hcpos
    have hsub := intervalIntegral.integral_comp_add_mul
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f := fun x : ℝ => P.eval x)
      (c := b - a) (d := a) hcne
    have hQeval : ∀ t : ℝ, Q.eval t = P.eval (a + (b - a) * t) := by
      intro t
      simp [Q, eval_comp]
    have hzero : a + (b - a) * (0 : ℝ) = a := by ring
    have hone : a + (b - a) * (1 : ℝ) = b := by ring
    have hleft :
        ∫ x in (0 : ℝ)..1, Q.eval x =
          (b - a)⁻¹ * ∫ x in a..b, P.eval x := by
      calc
        ∫ x in (0 : ℝ)..1, Q.eval x =
            ∫ x in (0 : ℝ)..1, P.eval (a + (b - a) * x) := by
          apply intervalIntegral.integral_congr
          intro x _hx
          exact hQeval x
        _ = (b - a)⁻¹ * ∫ x in a..b, P.eval x := by
          simpa [hzero, hone, smul_eq_mul] using hsub
    rw [hleft] at hsim
    have hmid : a + (b - a) * ((1 : ℝ) / 2) = (a + b) / 2 := by ring
    rw [hQeval, hQeval, hQeval, hzero, hmid, hone] at hsim
    field_simp [hcne] at hsim ⊢
    linarith

private lemma putnam_2016_a6_mid_mem_Icc {a b : ℝ} (hab : a ≤ b) :
    (a + b) / 2 ∈ Icc a b := by
  constructor <;> linarith

private lemma putnam_2016_a6_interval_nonneg_bound
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ))
    {a b M : ℝ} (hab : a ≤ b)
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ P.eval x)
    (hroot : P.eval a = 0 ∨ P.eval b = 0)
    (hbound : ∀ x ∈ Icc a b, |P.eval x| ≤ M) :
    ∫ x in a..b, |P.eval x| ≤ (5 / 6) * (b - a) * M := by
  have hIntAbs :
      ∫ x in a..b, |P.eval x| = ∫ x in a..b, P.eval x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxI : x ∈ Icc a b := by
      simpa [uIcc_of_le hab] using hx
    exact abs_of_nonneg (hnonneg x hxI)
  rw [hIntAbs, putnam_2016_a6_cubic_interval_simpson P hdeg hab]
  have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
  have hmid_mem : (a + b) / 2 ∈ Icc a b := putnam_2016_a6_mid_mem_Icc hab
  have hmid_le : P.eval ((a + b) / 2) ≤ M := by
    have h := hbound ((a + b) / 2) hmid_mem
    simpa [abs_of_nonneg (hnonneg ((a + b) / 2) hmid_mem)] using h
  rcases hroot with ha | hb
  · have hb_le : P.eval b ≤ M := by
      have h := hbound b ⟨hab, le_rfl⟩
      simpa [abs_of_nonneg (hnonneg b ⟨hab, le_rfl⟩)] using h
    rw [ha]
    nlinarith
  · have ha_le : P.eval a ≤ M := by
      have h := hbound a ⟨le_rfl, hab⟩
      simpa [abs_of_nonneg (hnonneg a ⟨le_rfl, hab⟩)] using h
    rw [hb]
    nlinarith

private lemma putnam_2016_a6_interval_sign_bound
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ))
    {a b M : ℝ} (hab : a ≤ b)
    (hsign :
      (∀ x ∈ Icc a b, 0 ≤ P.eval x) ∨
      (∀ x ∈ Icc a b, P.eval x ≤ 0))
    (hroot : P.eval a = 0 ∨ P.eval b = 0)
    (hbound : ∀ x ∈ Icc a b, |P.eval x| ≤ M) :
    ∫ x in a..b, |P.eval x| ≤ (5 / 6) * (b - a) * M := by
  rcases hsign with hnonneg | hnonpos
  · exact putnam_2016_a6_interval_nonneg_bound P hdeg hab hnonneg hroot hbound
  · have hdeg_neg : (-P).degree ≤ (3 : WithBot ℕ) := by
      simpa [Polynomial.degree_neg] using hdeg
    have hnonneg_neg : ∀ x ∈ Icc a b, 0 ≤ (-P).eval x := by
      intro x hx
      simpa using neg_nonneg.mpr (hnonpos x hx)
    have hroot_neg : (-P).eval a = 0 ∨ (-P).eval b = 0 := by
      rcases hroot with ha | hb
      · left
        simp [ha]
      · right
        simp [hb]
    have hbound_neg : ∀ x ∈ Icc a b, |(-P).eval x| ≤ M := by
      intro x hx
      simpa [Polynomial.eval_neg] using hbound x hx
    simpa [Polynomial.eval_neg, abs_neg] using
      putnam_2016_a6_interval_nonneg_bound (-P) hdeg_neg hab
        hnonneg_neg hroot_neg hbound_neg

private lemma putnam_2016_a6_sign_on_interval_of_no_roots
    (P : Polynomial ℝ) {a b : ℝ}
    (hno : ∀ x ∈ Ioo a b, P.eval x ≠ 0) :
    (∀ x ∈ Icc a b, 0 ≤ P.eval x) ∨
      (∀ x ∈ Icc a b, P.eval x ≤ 0) := by
  by_cases hpos : ∃ x ∈ Icc a b, 0 < P.eval x
  · left
    rcases hpos with ⟨x, hx, hxpos⟩
    intro y hy
    by_contra hyneg
    have hylt : P.eval y < 0 := lt_of_not_ge hyneg
    have hzero_mem : (0 : ℝ) ∈ uIcc (P.eval x) (P.eval y) := by
      rw [uIcc_of_ge ((le_of_lt hylt).trans hxpos.le)]
      exact ⟨hylt.le, hxpos.le⟩
    have hcont : ContinuousOn (fun t => P.eval t) (uIcc x y) :=
      (Polynomial.continuous P).continuousOn
    rcases intermediate_value_uIcc hcont hzero_mem with ⟨z, hzxy, hz⟩
    have hzroot : P.eval z = 0 := hz
    have hzIoo : z ∈ Ioo a b := by
      by_cases hxy : x ≤ y
      · have hzI : z ∈ Icc x y := by
          simpa [uIcc_of_le hxy] using hzxy
        have hzne_x : z ≠ x := by
          intro hzx
          rw [← hzx, hzroot] at hxpos
          exact (lt_irrefl (0 : ℝ)) hxpos
        have hzne_y : z ≠ y := by
          intro hzy
          rw [← hzy, hzroot] at hylt
          exact (lt_irrefl (0 : ℝ)) hylt
        exact ⟨lt_of_le_of_lt hx.1 (lt_of_le_of_ne hzI.1 (Ne.symm hzne_x)),
          lt_of_lt_of_le (lt_of_le_of_ne hzI.2 hzne_y) hy.2⟩
      · have hyx : y ≤ x := le_of_not_ge hxy
        have hzI : z ∈ Icc y x := by
          simpa [uIcc_of_ge hyx] using hzxy
        have hzne_x : z ≠ x := by
          intro hzx
          rw [← hzx, hzroot] at hxpos
          exact (lt_irrefl (0 : ℝ)) hxpos
        have hzne_y : z ≠ y := by
          intro hzy
          rw [← hzy, hzroot] at hylt
          exact (lt_irrefl (0 : ℝ)) hylt
        exact ⟨lt_of_le_of_lt hy.1 (lt_of_le_of_ne hzI.1 (Ne.symm hzne_y)),
          lt_of_lt_of_le (lt_of_le_of_ne hzI.2 hzne_x) hx.2⟩
    exact hno z hzIoo hzroot
  · right
    intro x hx
    exact le_of_not_gt (by
      intro hxpos
      exact hpos ⟨x, hx, hxpos⟩)

private lemma putnam_2016_a6_interval_bound_of_no_roots
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ))
    {a b M : ℝ} (hab : a ≤ b)
    (hroot : P.eval a = 0 ∨ P.eval b = 0)
    (hno : ∀ x ∈ Ioo a b, P.eval x ≠ 0)
    (hbound : ∀ x ∈ Icc a b, |P.eval x| ≤ M) :
    ∫ x in a..b, |P.eval x| ≤ (5 / 6) * (b - a) * M := by
  exact putnam_2016_a6_interval_sign_bound P hdeg hab
    (putnam_2016_a6_sign_on_interval_of_no_roots P hno) hroot hbound

private lemma putnam_2016_a6_ne_zero_of_degree_three
    {P : Polynomial ℝ} (hdeg : P.degree = (3 : WithBot ℕ)) : P ≠ 0 := by
  intro hP
  rw [hP, degree_zero] at hdeg
  norm_num at hdeg

private lemma putnam_2016_a6_mem_rootSet
    {P : Polynomial ℝ} (hPne : P ≠ 0) {x : ℝ} (hx : P.eval x = 0) :
    x ∈ P.rootSet ℝ := by
  rw [Polynomial.mem_rootSet]
  exact ⟨hPne, by simpa using hx⟩

private lemma putnam_2016_a6_no_four_distinct_roots
    (P : Polynomial ℝ) (hdeg : P.degree ≤ (3 : WithBot ℕ))
    (hPne : P ≠ 0) {a b c d : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : P.eval a = 0) (hb : P.eval b = 0)
    (hc : P.eval c = 0) (hd : P.eval d = 0) : False := by
  let S : Set ℝ := {a, b, c, d}
  have hSsub : S ⊆ P.rootSet ℝ := by
    intro x hx
    simp [S] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact putnam_2016_a6_mem_rootSet hPne ha
    · exact putnam_2016_a6_mem_rootSet hPne hb
    · exact putnam_2016_a6_mem_rootSet hPne hc
    · exact putnam_2016_a6_mem_rootSet hPne hd
  have hScard : S.ncard = 4 := by
    simp [S, hab, hac, had, hbc, hbd, hcd]
  have hle_root : S.ncard ≤ (P.rootSet ℝ).ncard := Set.ncard_le_ncard hSsub
  have hroot_le_nat := Polynomial.ncard_rootSet_le P ℝ
  have hnat_le : P.natDegree ≤ 3 := Polynomial.natDegree_le_iff_degree_le.mpr hdeg
  omega

private lemma putnam_2016_a6_global_bound_on_interval
    {P : Polynomial ℝ} {M a b : ℝ}
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, |P.eval x| ≤ M)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∀ x ∈ Icc a b, |P.eval x| ≤ M := by
  intro x hx
  exact hbound x ⟨le_trans ha hx.1, le_trans hx.2 hb⟩

private lemma putnam_2016_a6_upper_bound_aux
    (P : Polynomial ℝ) (hdeg : P.degree = (3 : WithBot ℕ))
    {M : ℝ}
    (hroot : ∃ x ∈ Icc (0 : ℝ) 1, P.eval x = 0)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, |P.eval x| ≤ M) :
    ∫ x in (0 : ℝ)..1, |P.eval x| ≤ (5 / 6) * M := by
  classical
  have hdeg_le : P.degree ≤ (3 : WithBot ℕ) := le_of_eq hdeg
  have hPne : P ≠ 0 := putnam_2016_a6_ne_zero_of_degree_three hdeg
  let Z : Set ℝ := {x | x ∈ Icc (0 : ℝ) 1 ∧ P.eval x = 0}
  have hZfinite : Z.Finite := by
    have hsub : Z ⊆ P.rootSet ℝ := by
      intro x hx
      exact putnam_2016_a6_mem_rootSet hPne hx.2
    exact (Polynomial.rootSet_finite P ℝ).subset hsub
  have hZnonempty : Z.Nonempty := by
    rcases hroot with ⟨x, hxI, hxroot⟩
    exact ⟨x, hxI, hxroot⟩
  let F : Finset ℝ := hZfinite.toFinset
  have hFmem : ∀ x, x ∈ F ↔ x ∈ Z := by
    intro x
    simp [F]
  have hFne : F.Nonempty := by
    rcases hZnonempty with ⟨x, hx⟩
    exact ⟨x, (hFmem x).2 hx⟩
  let zmin : ℝ := F.min' hFne
  let zmax : ℝ := F.max' hFne
  have hzminF : zmin ∈ F := Finset.min'_mem F hFne
  have hzmaxF : zmax ∈ F := Finset.max'_mem F hFne
  have hzminZ : zmin ∈ Z := (hFmem zmin).1 hzminF
  have hzmaxZ : zmax ∈ Z := (hFmem zmax).1 hzmaxF
  have hzminI : zmin ∈ Icc (0 : ℝ) 1 := hzminZ.1
  have hzmaxI : zmax ∈ Icc (0 : ℝ) 1 := hzmaxZ.1
  have hzmin_root : P.eval zmin = 0 := hzminZ.2
  have hzmax_root : P.eval zmax = 0 := hzmaxZ.2
  have hzmin_le_all : ∀ z ∈ Z, zmin ≤ z := by
    intro z hz
    exact Finset.min'_le F z ((hFmem z).2 hz)
  have hall_le_zmax : ∀ z ∈ Z, z ≤ zmax := by
    intro z hz
    exact Finset.le_max' F z ((hFmem z).2 hz)
  have hzmin_le_zmax : zmin ≤ zmax := hzmin_le_all zmax hzmaxZ
  have hcont_abs : Continuous (fun x : ℝ => |P.eval x|) := (Polynomial.continuous P).abs
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => |P.eval x|) volume a b :=
    fun a b => hcont_abs.intervalIntegrable a b
  have hno_left : ∀ x ∈ Ioo (0 : ℝ) zmin, P.eval x ≠ 0 := by
    intro x hx hxroot
    rcases hx with ⟨hx0, hxzmin⟩
    have hxZ : x ∈ Z := ⟨⟨le_of_lt hx0, le_trans (le_of_lt hxzmin) hzminI.2⟩, hxroot⟩
    have hle := hzmin_le_all x hxZ
    linarith
  have hno_right : ∀ x ∈ Ioo zmax (1 : ℝ), P.eval x ≠ 0 := by
    intro x hx hxroot
    rcases hx with ⟨hzmaxx, hx1⟩
    have hxZ : x ∈ Z := ⟨⟨le_trans hzmaxI.1 (le_of_lt hzmaxx), le_of_lt hx1⟩, hxroot⟩
    have hle := hall_le_zmax x hxZ
    linarith
  have hleft_bound :
      ∫ x in (0 : ℝ)..zmin, |P.eval x| ≤ (5 / 6) * (zmin - 0) * M :=
    putnam_2016_a6_interval_bound_of_no_roots P hdeg_le hzminI.1
      (Or.inr hzmin_root) hno_left
      (putnam_2016_a6_global_bound_on_interval hbound (by norm_num) hzminI.2)
  have hright_bound :
      ∫ x in zmax..1, |P.eval x| ≤ (5 / 6) * (1 - zmax) * M :=
    putnam_2016_a6_interval_bound_of_no_roots P hdeg_le hzmaxI.2
      (Or.inl hzmax_root) hno_right
      (putnam_2016_a6_global_bound_on_interval hbound hzmaxI.1 (by norm_num))
  by_cases hsame : zmin = zmax
  · have hright_bound_same :
        ∫ x in zmin..1, |P.eval x| ≤ (5 / 6) * (1 - zmin) * M := by
      rw [hsame]
      exact hright_bound
    subst zmax
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint (0 : ℝ) zmin) (hint zmin 1)
    calc
      ∫ x in (0 : ℝ)..1, |P.eval x| =
          (∫ x in (0 : ℝ)..zmin, |P.eval x|) +
            (∫ x in zmin..1, |P.eval x|) := by
        simpa [add_assoc] using hsplit.symm
      _ ≤ (5 / 6) * (zmin - 0) * M + (5 / 6) * (1 - zmin) * M := by
        exact _root_.add_le_add hleft_bound hright_bound_same
      _ = (5 / 6) * M := by ring
  · have hzmin_lt_zmax : zmin < zmax := lt_of_le_of_ne hzmin_le_zmax hsame
    by_cases hmid_exists : ∃ z ∈ Ioo zmin zmax, P.eval z = 0
    · rcases hmid_exists with ⟨zmid, hzmidIoo, hzmid_root⟩
      have hno_min_mid : ∀ x ∈ Ioo zmin zmid, P.eval x ≠ 0 := by
        intro x hx hxroot
        exact putnam_2016_a6_no_four_distinct_roots P hdeg_le hPne
          (ne_of_lt hzmidIoo.1)
          (ne_of_lt hzmin_lt_zmax)
          (ne_of_lt hx.1)
          (ne_of_lt hzmidIoo.2)
          (Ne.symm (ne_of_lt hx.2))
          (Ne.symm (ne_of_lt (lt_trans hx.2 hzmidIoo.2)))
          hzmin_root hzmid_root hzmax_root hxroot
      have hno_mid_max : ∀ x ∈ Ioo zmid zmax, P.eval x ≠ 0 := by
        intro x hx hxroot
        exact putnam_2016_a6_no_four_distinct_roots P hdeg_le hPne
          (ne_of_lt hzmidIoo.1)
          (ne_of_lt hzmin_lt_zmax)
          (ne_of_lt (lt_trans hzmidIoo.1 hx.1))
          (ne_of_lt hzmidIoo.2)
          (ne_of_lt hx.1)
          (Ne.symm (ne_of_lt hx.2))
          hzmin_root hzmid_root hzmax_root hxroot
      have hmin_mid_bound :
          ∫ x in zmin..zmid, |P.eval x| ≤ (5 / 6) * (zmid - zmin) * M :=
        putnam_2016_a6_interval_bound_of_no_roots P hdeg_le (le_of_lt hzmidIoo.1)
          (Or.inl hzmin_root) hno_min_mid
          (putnam_2016_a6_global_bound_on_interval hbound hzminI.1
            (le_trans (le_of_lt hzmidIoo.2) hzmaxI.2))
      have hmid_max_bound :
          ∫ x in zmid..zmax, |P.eval x| ≤ (5 / 6) * (zmax - zmid) * M :=
        putnam_2016_a6_interval_bound_of_no_roots P hdeg_le (le_of_lt hzmidIoo.2)
          (Or.inr hzmax_root) hno_mid_max
          (putnam_2016_a6_global_bound_on_interval hbound
            (le_trans hzminI.1 (le_of_lt hzmidIoo.1)) hzmaxI.2)
      have hsplit_left_mid := intervalIntegral.integral_add_adjacent_intervals
        (hint (0 : ℝ) zmin) (hint zmin zmid)
      have hsplit_to_zmax := intervalIntegral.integral_add_adjacent_intervals
        (hint (0 : ℝ) zmid) (hint zmid zmax)
      have hsplit_all := intervalIntegral.integral_add_adjacent_intervals
        (hint (0 : ℝ) zmax) (hint zmax 1)
      calc
        ∫ x in (0 : ℝ)..1, |P.eval x| =
            (∫ x in (0 : ℝ)..zmax, |P.eval x|) +
              (∫ x in zmax..1, |P.eval x|) := by
          exact hsplit_all.symm
        _ = ((∫ x in (0 : ℝ)..zmid, |P.eval x|) +
              (∫ x in zmid..zmax, |P.eval x|)) +
              (∫ x in zmax..1, |P.eval x|) := by
          rw [← hsplit_to_zmax]
        _ = (((∫ x in (0 : ℝ)..zmin, |P.eval x|) +
                (∫ x in zmin..zmid, |P.eval x|)) +
              (∫ x in zmid..zmax, |P.eval x|)) +
              (∫ x in zmax..1, |P.eval x|) := by
          rw [← hsplit_left_mid]
        _ ≤ ((5 / 6) * (zmin - 0) * M + (5 / 6) * (zmid - zmin) * M) +
              (5 / 6) * (zmax - zmid) * M + (5 / 6) * (1 - zmax) * M := by
          exact _root_.add_le_add
            (_root_.add_le_add (_root_.add_le_add hleft_bound hmin_mid_bound)
              hmid_max_bound) hright_bound
        _ = (5 / 6) * M := by ring
    · have hno_mid : ∀ x ∈ Ioo zmin zmax, P.eval x ≠ 0 := by
        intro x hx hxroot
        exact hmid_exists ⟨x, hx, hxroot⟩
      have hmid_bound :
          ∫ x in zmin..zmax, |P.eval x| ≤ (5 / 6) * (zmax - zmin) * M :=
        putnam_2016_a6_interval_bound_of_no_roots P hdeg_le hzmin_le_zmax
          (Or.inl hzmin_root) hno_mid
          (putnam_2016_a6_global_bound_on_interval hbound hzminI.1 hzmaxI.2)
      have hsplit_mid := intervalIntegral.integral_add_adjacent_intervals
        (hint (0 : ℝ) zmin) (hint zmin zmax)
      have hsplit_all := intervalIntegral.integral_add_adjacent_intervals
        (hint (0 : ℝ) zmax) (hint zmax 1)
      calc
        ∫ x in (0 : ℝ)..1, |P.eval x| =
            (∫ x in (0 : ℝ)..zmax, |P.eval x|) +
              (∫ x in zmax..1, |P.eval x|) := by
          exact hsplit_all.symm
        _ = ((∫ x in (0 : ℝ)..zmin, |P.eval x|) +
              (∫ x in zmin..zmax, |P.eval x|)) +
              (∫ x in zmax..1, |P.eval x|) := by
          rw [← hsplit_mid]
        _ ≤ (5 / 6) * (zmin - 0) * M +
              (5 / 6) * (zmax - zmin) * M +
              (5 / 6) * (1 - zmax) * M := by
          exact _root_.add_le_add (_root_.add_le_add hleft_bound hmid_bound) hright_bound
        _ = (5 / 6) * M := by ring

private noncomputable def putnam_2016_a6_extremal : Polynomial ℝ :=
  monomial 3 4 + monomial 2 (-8) + monomial 1 5

private lemma putnam_2016_a6_extremal_eval (x : ℝ) :
    putnam_2016_a6_extremal.eval x = 4 * x ^ 3 - 8 * x ^ 2 + 5 * x := by
  simp [putnam_2016_a6_extremal, eval_add, eval_monomial]
  ring

private lemma putnam_2016_a6_extremal_degree :
    putnam_2016_a6_extremal.degree = (3 : WithBot ℕ) := by
  apply degree_eq_of_le_of_coeff_ne_zero
  · rw [degree_le_iff_coeff_zero]
    intro m hm
    have hm3 : 3 < m := by exact_mod_cast hm
    have h0 : 3 ≠ m := by omega
    have h1 : 2 ≠ m := by omega
    have h2 : 1 ≠ m := by omega
    simp [putnam_2016_a6_extremal, coeff_add, coeff_monomial, h0, h1, h2]
  · norm_num [putnam_2016_a6_extremal, coeff_add, coeff_monomial]

private lemma putnam_2016_a6_extremal_nonneg {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ putnam_2016_a6_extremal.eval x := by
  rw [putnam_2016_a6_extremal_eval]
  have hs : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
  have hfac : 0 ≤ 4 * (x - 1) ^ 2 + 1 := by nlinarith
  nlinarith [mul_nonneg hx.1 hfac]

private lemma putnam_2016_a6_extremal_le_one {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    putnam_2016_a6_extremal.eval x ≤ 1 := by
  rw [putnam_2016_a6_extremal_eval]
  have hs : 0 ≤ (x - (1 : ℝ) / 2) ^ 2 := sq_nonneg (x - (1 : ℝ) / 2)
  have hfac : 0 ≤ 4 * (x - (1 : ℝ) / 2) ^ 2 := mul_nonneg (by norm_num) hs
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hprod : 0 ≤ 4 * (x - (1 : ℝ) / 2) ^ 2 * (1 - x) := mul_nonneg hfac hx1
  have hident :
      1 - (4 * x ^ 3 - 8 * x ^ 2 + 5 * x) =
        4 * (x - (1 : ℝ) / 2) ^ 2 * (1 - x) := by
    ring
  nlinarith [mul_nonneg hfac hx1, hident]

private lemma putnam_2016_a6_extremal_abs_le_one {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |putnam_2016_a6_extremal.eval x| ≤ 1 := by
  rw [abs_of_nonneg (putnam_2016_a6_extremal_nonneg hx)]
  exact putnam_2016_a6_extremal_le_one hx

private lemma putnam_2016_a6_extremal_integral :
    ∫ x in (0 : ℝ)..1, |putnam_2016_a6_extremal.eval x| = 5 / 6 := by
  have hIntAbs :
      ∫ x in (0 : ℝ)..1, |putnam_2016_a6_extremal.eval x| =
        ∫ x in (0 : ℝ)..1, putnam_2016_a6_extremal.eval x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    exact abs_of_nonneg (putnam_2016_a6_extremal_nonneg hxI)
  rw [hIntAbs, putnam_2016_a6_cubic_simpson putnam_2016_a6_extremal
    (le_of_eq putnam_2016_a6_extremal_degree)]
  norm_num [putnam_2016_a6_extremal, eval_add, eval_monomial]

private lemma putnam_2016_a6_extremal_sSup :
    sSup {y | ∃ x ∈ Icc (0 : ℝ) 1,
      y = |putnam_2016_a6_extremal.eval x|} = 1 := by
  let S : Set ℝ := {y | ∃ x ∈ Icc (0 : ℝ) 1,
      y = |putnam_2016_a6_extremal.eval x|}
  have hOneMem : (1 : ℝ) ∈ S := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    norm_num [putnam_2016_a6_extremal, eval_add, eval_monomial]
  have hS_nonempty : S.Nonempty := ⟨1, hOneMem⟩
  have hS_upper : ∀ y ∈ S, y ≤ 1 := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact putnam_2016_a6_extremal_abs_le_one hx
  have hBdd : BddAbove S := ⟨1, hS_upper⟩
  have hle : sSup S ≤ 1 := csSup_le hS_nonempty hS_upper
  have hge : 1 ≤ sSup S := by
    apply le_csSup hBdd
    exact hOneMem
  exact le_antisymm hle hge

noncomputable abbrev putnam_2016_a6_solution : ℝ := 5 / 6
-- 5 / 6
/--
Find the smallest constant $C$ such that for every real polynomial $P(x)$ of degree $3$ that has a root in the interval $[0,1]$,
\[
\int_0^1 \left| P(x) \right|\,dx \leq C \max_{x \in [0,1]} \left| P(x) \right|.
\]
-/
theorem putnam_2016_a6
  (p : ℝ → Prop)
  (hp : ∀ c, p c ↔
          ∀ P : Polynomial ℝ, P.degree = 3 →
          (∃ x ∈ Icc 0 1, P.eval x = 0) →
          ∫ x in (0)..1, |P.eval x| ≤ c * (sSup {y | ∃ x ∈ Icc 0 1, y = |P.eval x|})) :
  IsLeast {c | p c} putnam_2016_a6_solution :=
by
  constructor
  · apply (hp putnam_2016_a6_solution).2
    intro P hdeg hroot
    have hbound :
        ∀ x ∈ Icc (0 : ℝ) 1,
          |P.eval x| ≤ sSup {y | ∃ x ∈ Icc (0 : ℝ) 1, y = |P.eval x|} := by
      intro x hx
      have hcont : ContinuousOn (fun t : ℝ => |P.eval t|) (Icc (0 : ℝ) 1) :=
        (Polynomial.continuous P).abs.continuousOn
      have hle := hcont.le_sSup_image_Icc hx
      simpa [Set.image, eq_comm] using hle
    simpa [putnam_2016_a6_solution] using
      putnam_2016_a6_upper_bound_aux P hdeg hroot hbound
  · intro c hc
    have hc' := (hp c).1 hc
    have hroot_ext :
        ∃ x ∈ Icc (0 : ℝ) 1, putnam_2016_a6_extremal.eval x = 0 := by
      refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      norm_num [putnam_2016_a6_extremal, eval_add, eval_monomial]
    have hineq := hc' putnam_2016_a6_extremal
      putnam_2016_a6_extremal_degree hroot_ext
    rw [putnam_2016_a6_extremal_integral, putnam_2016_a6_extremal_sSup] at hineq
    norm_num [putnam_2016_a6_solution] at hineq ⊢
    linarith
