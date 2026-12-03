import Mathlib

open Set

private lemma continuous_nonzero_forall_pos_or_forall_neg {g : ℝ → ℝ}
    (hg : Continuous g) (hgz : ∀ x : ℝ, g x ≠ 0) :
    (∀ x : ℝ, 0 < g x) ∨ (∀ x : ℝ, g x < 0) := by
  by_cases h0pos : 0 < g 0
  · left
    intro x
    by_contra hxnot
    have hxle : g x ≤ 0 := le_of_not_gt hxnot
    have hxlt : g x < 0 := lt_of_le_of_ne hxle (hgz x)
    have hmem : 0 ∈ Icc (g x) (g 0) := ⟨le_of_lt hxlt, le_of_lt h0pos⟩
    obtain ⟨y, hy⟩ := intermediate_value_univ x 0 hg hmem
    exact hgz y hy
  · right
    have h0lt : g 0 < 0 := by
      exact lt_of_le_of_ne (le_of_not_gt h0pos) (hgz 0)
    intro x
    by_contra hxnot
    have hxge : 0 ≤ g x := le_of_not_gt hxnot
    have hxpos : 0 < g x := lt_of_le_of_ne hxge (Ne.symm (hgz x))
    have hmem : 0 ∈ Icc (g 0) (g x) := ⟨le_of_lt h0lt, le_of_lt hxpos⟩
    obtain ⟨y, hy⟩ := intermediate_value_univ 0 x hg hmem
    exact hgz y hy

private lemma not_forall_pos_of_deriv_deriv_neg {g : ℝ → ℝ}
    (hg : Differentiable ℝ g)
    (hderiv2 : ∀ x : ℝ, deriv (deriv g) x < 0)
    (hgpos : ∀ x : ℝ, 0 < g x) : False := by
  have hanti : StrictAnti (deriv g) := strictAnti_of_deriv_neg hderiv2
  have hsome : ∃ b : ℝ, deriv g b ≠ 0 := by
    by_cases h0 : deriv g 0 = 0
    · refine ⟨1, ?_⟩
      have hlt : deriv g 1 < deriv g 0 := hanti zero_lt_one
      linarith
    · exact ⟨0, h0⟩
  rcases hsome with ⟨b, hbne⟩
  rcases lt_or_gt_of_ne hbne with hdb_neg | hdb_pos
  · let y : ℝ := b + (g b + 1) / (-(deriv g b))
    have hgb1 : 0 < g b + 1 := by linarith [hgpos b]
    have hdenpos : 0 < -(deriv g b) := neg_pos.mpr hdb_neg
    have hquotpos : 0 < (g b + 1) / (-(deriv g b)) := div_pos hgb1 hdenpos
    have hby : b < y := by
      dsimp [y]
      linarith
    obtain ⟨c, hc, hcderiv⟩ :=
      exists_deriv_eq_slope g hby hg.continuous.continuousOn hg.differentiableOn
    have hbc : b < c := hc.1
    have hdc : deriv g c < deriv g b := hanti hbc
    have hdenne : y - b ≠ 0 := by linarith
    have hslope_mul : g y - g b = (y - b) * deriv g c := by
      have htmp : (y - b) * deriv g c = g y - g b := by
        rw [hcderiv]
        field_simp [hdenne]
      exact htmp.symm
    have hycalc : (y - b) * deriv g b = -(g b + 1) := by
      dsimp [y]
      field_simp [hbne]
      ring
    have hmain : g y - g b < -(g b + 1) := by
      calc
        g y - g b = (y - b) * deriv g c := hslope_mul
        _ < (y - b) * deriv g b := mul_lt_mul_of_pos_left hdc (sub_pos.mpr hby)
        _ = -(g b + 1) := hycalc
    have hypos := hgpos y
    linarith
  · let x : ℝ := b - (g b + 1) / deriv g b
    have hgb1 : 0 < g b + 1 := by linarith [hgpos b]
    have hquotpos : 0 < (g b + 1) / deriv g b := div_pos hgb1 hdb_pos
    have hxb : x < b := by
      dsimp [x]
      linarith
    obtain ⟨c, hc, hcderiv⟩ :=
      exists_deriv_eq_slope g hxb hg.continuous.continuousOn hg.differentiableOn
    have hcb : c < b := hc.2
    have hdc : deriv g b < deriv g c := hanti hcb
    have hdenne : b - x ≠ 0 := by linarith
    have hslope_mul : g b - g x = (b - x) * deriv g c := by
      have htmp : (b - x) * deriv g c = g b - g x := by
        rw [hcderiv]
        field_simp [hdenne]
      exact htmp.symm
    have hxcalc : (b - x) * deriv g b = g b + 1 := by
      dsimp [x]
      field_simp [hbne]
      ring
    have hmain : g b - g x > g b + 1 := by
      calc
        g b - g x = (b - x) * deriv g c := hslope_mul
        _ > (b - x) * deriv g b := mul_lt_mul_of_pos_left hdc (sub_pos.mpr hxb)
        _ = g b + 1 := hxcalc
    have hxpos := hgpos x
    linarith

private lemma same_sign_of_second_deriv {g : ℝ → ℝ}
    (hg : Differentiable ℝ g)
    (h2g_cont : Continuous (iteratedDeriv 2 g))
    (hg_ne : ∀ x : ℝ, g x ≠ 0)
    (h2g_ne : ∀ x : ℝ, iteratedDeriv 2 g x ≠ 0) :
    ((∀ x : ℝ, 0 < g x) ∧ (∀ x : ℝ, 0 < iteratedDeriv 2 g x)) ∨
      ((∀ x : ℝ, g x < 0) ∧ (∀ x : ℝ, iteratedDeriv 2 g x < 0)) := by
  have hg_sign := continuous_nonzero_forall_pos_or_forall_neg hg.continuous hg_ne
  have h2g_sign := continuous_nonzero_forall_pos_or_forall_neg h2g_cont h2g_ne
  rcases hg_sign with hgpos | hgneg
  · rcases h2g_sign with h2gpos | h2gneg
    · exact Or.inl ⟨hgpos, h2gpos⟩
    · exfalso
      have hderiv2 : ∀ x : ℝ, deriv (deriv g) x < 0 := by
        intro x
        simpa [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
          using h2gneg x
      exact not_forall_pos_of_deriv_deriv_neg hg hderiv2 hgpos
  · rcases h2g_sign with h2gpos | h2gneg
    · exfalso
      have hnegpos : ∀ x : ℝ, 0 < (-g) x := by
        intro x
        simpa using neg_pos.mpr (hgneg x)
      have hderiv2 : ∀ x : ℝ, deriv (deriv (-g)) x < 0 := by
        intro x
        have hsecond_neg : iteratedDeriv 2 (-g) x < 0 := by
          rw [iteratedDeriv_neg]
          linarith [h2gpos x]
        simpa [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
          using hsecond_neg
      exact not_forall_pos_of_deriv_deriv_neg hg.neg hderiv2 hnegpos
    · exact Or.inr ⟨hgneg, h2gneg⟩

/--
Let $f$ be a real function on the real line with continuous third derivative.  Prove that there exists a point $a$ such that \[f(a)\cdot f'(a) \cdot f''(a) \cdot f'''(a)\geq 0 .\]
-/
theorem putnam_1998_a3
(f : ℝ → ℝ)
(hf : ContDiff ℝ 3 f)
: ∃ a : ℝ, (f a) * (deriv f a) * (iteratedDeriv 2 f a) * (iteratedDeriv 3 f a) ≥ 0 := by
  by_contra hno
  have hprodneg : ∀ a : ℝ,
      (f a) * (deriv f a) * (iteratedDeriv 2 f a) * (iteratedDeriv 3 f a) < 0 := by
    intro a
    exact lt_of_not_ge (by intro hnonneg; exact hno ⟨a, hnonneg⟩)
  have hprod_ne : ∀ a : ℝ,
      (f a) * (deriv f a) * (iteratedDeriv 2 f a) * (iteratedDeriv 3 f a) ≠ 0 :=
    fun a => ne_of_lt (hprodneg a)
  have hf_ne : ∀ a : ℝ, f a ≠ 0 := by
    intro a
    have h1 := (mul_ne_zero_iff.mp (hprod_ne a)).1
    have h2 := (mul_ne_zero_iff.mp h1).1
    exact (mul_ne_zero_iff.mp h2).1
  have hd1_ne : ∀ a : ℝ, deriv f a ≠ 0 := by
    intro a
    have h1 := (mul_ne_zero_iff.mp (hprod_ne a)).1
    have h2 := (mul_ne_zero_iff.mp h1).1
    exact (mul_ne_zero_iff.mp h2).2
  have hd2_ne : ∀ a : ℝ, iteratedDeriv 2 f a ≠ 0 := by
    intro a
    have h1 := (mul_ne_zero_iff.mp (hprod_ne a)).1
    exact (mul_ne_zero_iff.mp h1).2
  have hd3_ne : ∀ a : ℝ, iteratedDeriv 3 f a ≠ 0 := by
    intro a
    exact (mul_ne_zero_iff.mp (hprod_ne a)).2
  have hfdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1diff : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using (hf.differentiable_iteratedDeriv 1 (by norm_num))
  have h02 := same_sign_of_second_deriv hfdiff
    (hf.continuous_iteratedDeriv 2 (by norm_num)) hf_ne hd2_ne
  have hd3_cont : Continuous (iteratedDeriv 3 f) := hf.continuous_iteratedDeriv 3 (by norm_num)
  have hd1_second_cont : Continuous (iteratedDeriv 2 (deriv f)) := by
    simpa [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ'] using hd3_cont
  have hd1_second_ne : ∀ a : ℝ, iteratedDeriv 2 (deriv f) a ≠ 0 := by
    intro a
    simpa [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ'] using hd3_ne a
  have h13 := same_sign_of_second_deriv hd1diff hd1_second_cont hd1_ne hd1_second_ne
  have h02mul : 0 < f 0 * iteratedDeriv 2 f 0 := by
    rcases h02 with h02pos | h02neg
    · exact mul_pos (h02pos.1 0) (h02pos.2 0)
    · exact mul_pos_of_neg_of_neg (h02neg.1 0) (h02neg.2 0)
  have h13mul : 0 < deriv f 0 * iteratedDeriv 3 f 0 := by
    rcases h13 with h13pos | h13neg
    · simpa [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ'] using
        mul_pos (h13pos.1 0) (h13pos.2 0)
    · simpa [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ'] using
        mul_pos_of_neg_of_neg (h13neg.1 0) (h13neg.2 0)
  have hprodpos : 0 < (f 0) * (deriv f 0) * (iteratedDeriv 2 f 0) * (iteratedDeriv 3 f 0) := by
    have hpair := mul_pos h02mul h13mul
    convert hpair using 1
    ring
  linarith [hprodneg 0, hprodpos]
