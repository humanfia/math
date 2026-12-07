import Mathlib

private theorem putnam_2003_a2_nnreal
    (n : ℕ)
    (hn : 0 < n)
    (a b : Fin n → NNReal) :
    (∏ i, a i) ^ ((1 : ℝ) / n) +
    (∏ i, b i) ^ ((1 : ℝ) / n) ≤
    (∏ i, (a i + b i)) ^ ((1 : ℝ) / n) := by
  set A : NNReal := (∏ i, a i) ^ ((1 : ℝ) / n) with hAdef
  set B : NNReal := (∏ i, b i) ^ ((1 : ℝ) / n) with hBdef
  set C : NNReal := (∏ i, (a i + b i)) ^ ((1 : ℝ) / n) with hCdef
  change A + B ≤ C
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hExp_nonneg : 0 ≤ (1 : ℝ) / n := div_nonneg zero_le_one (Nat.cast_nonneg n)
  by_cases hAzero : A = 0
  · have hprod_le : ∏ i, b i ≤ ∏ i, (a i + b i) := by
      exact Finset.prod_le_prod (fun i _ => by
        exact le_add_of_nonneg_left zero_le)
    have hb_le : B ≤ C := by
      rw [hBdef, hCdef]
      exact NNReal.rpow_le_rpow hprod_le hExp_nonneg
    simpa [hAzero] using hb_le
  · by_cases hBzero : B = 0
    · have hprod_le : ∏ i, a i ≤ ∏ i, (a i + b i) := by
        exact Finset.prod_le_prod (fun i _ => by
          exact le_add_of_nonneg_right zero_le)
      have ha_le : A ≤ C := by
        rw [hAdef, hCdef]
        exact NNReal.rpow_le_rpow hprod_le hExp_nonneg
      simpa [hBzero] using ha_le
    · have hApos : 0 < A := pos_iff_ne_zero.mpr hAzero
      have hBpos : 0 < B := pos_iff_ne_zero.mpr hBzero
      have hABpos : 0 < A + B := add_pos hApos hBpos
      have hABne : A + B ≠ 0 := ne_of_gt hABpos
      rw [hCdef, one_div]
      rw [NNReal.le_rpow_inv_iff hnR, NNReal.rpow_natCast]
      have hweight : A / (A + B) + B / (A + B) = 1 := by
        rw [← add_div]
        exact div_self hABne
      have hpoint : ∀ i : Fin n,
          (a i / A) ^ ((A / (A + B) : NNReal) : ℝ) *
              (b i / B) ^ ((B / (A + B) : NNReal) : ℝ) ≤
            (a i + b i) / (A + B) := by
        intro i
        calc
          (a i / A) ^ ((A / (A + B) : NNReal) : ℝ) *
              (b i / B) ^ ((B / (A + B) : NNReal) : ℝ) ≤
              A / (A + B) * (a i / A) + B / (A + B) * (b i / B) :=
            NNReal.geom_mean_le_arith_mean2_weighted
              (A / (A + B)) (B / (A + B)) (a i / A) (b i / B) hweight
          _ = (a i + b i) / (A + B) := by
            field_simp [hAzero, hBzero, hABne]
      have hprod_ineq :
          (∏ i, (a i / A) ^ ((A / (A + B) : NNReal) : ℝ) *
              (b i / B) ^ ((B / (A + B) : NNReal) : ℝ)) ≤
            ∏ i, (a i + b i) / (A + B) := by
        exact Finset.prod_le_prod (fun i _ => hpoint i)
      have hAdef' : A = (∏ i, a i) ^ ((n : ℝ)⁻¹) := by
        rw [hAdef, one_div]
      have hBdef' : B = (∏ i, b i) ^ ((n : ℝ)⁻¹) := by
        rw [hBdef, one_div]
      have hprodA : ∏ i, (a i / A) ^ ((A / (A + B) : NNReal) : ℝ) = 1 := by
        rw [NNReal.finsetProd_rpow]
        have hApow : A ^ n = ∏ i, a i := by
          rw [hAdef', NNReal.rpow_inv_natCast_pow _ hn0]
        have hdiv : ∏ i, a i / A = 1 := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← hApow]
          exact div_self (pow_ne_zero n hAzero)
        rw [hdiv]
        simp
      have hprodB : ∏ i, (b i / B) ^ ((B / (A + B) : NNReal) : ℝ) = 1 := by
        rw [NNReal.finsetProd_rpow]
        have hBpow : B ^ n = ∏ i, b i := by
          rw [hBdef', NNReal.rpow_inv_natCast_pow _ hn0]
        have hdiv : ∏ i, b i / B = 1 := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← hBpow]
          exact div_self (pow_ne_zero n hBzero)
        rw [hdiv]
        simp
      have hleft :
          (∏ i, (a i / A) ^ ((A / (A + B) : NNReal) : ℝ) *
              (b i / B) ^ ((B / (A + B) : NNReal) : ℝ)) = 1 := by
        rw [Finset.prod_mul_distrib, hprodA, hprodB, one_mul]
      have hscaled : 1 ≤ ∏ i, (a i + b i) / (A + B) := by
        calc
          1 = (∏ i, (a i / A) ^ ((A / (A + B) : NNReal) : ℝ) *
              (b i / B) ^ ((B / (A + B) : NNReal) : ℝ)) := hleft.symm
          _ ≤ ∏ i, (a i + b i) / (A + B) := hprod_ineq
      have hscaled' : 1 ≤ (∏ i, (a i + b i)) / (A + B) ^ n := by
        rwa [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          at hscaled
      have hDpos : 0 < (A + B) ^ n := pow_pos hABpos n
      rw [le_div_iff₀ hDpos] at hscaled'
      simpa [one_mul] using hscaled'

/--
Let $a_1,a_2,\dots,a_n$ and $b_1,b_2,\dots,b_n$ be nonnegative real numbers. Show that $(a_1a_2 \cdots a_n)^{1/n}+(b_1b_2 \cdots b_n)^{1/n} \leq [(a_1+b_1)(a_2+b_2) \cdots (a_n+b_n)]^{1/n}$.
-/
theorem putnam_2003_a2
    (n : ℕ)
    (hn : 0 < n)
    (a b : Fin n → ℝ)
    (abnneg : ∀ i, a i ≥ 0 ∧ b i ≥ 0) :
    (∏ i, a i) ^ ((1 : ℝ) / n) +
    (∏ i, b i) ^ ((1 : ℝ) / n) ≤
    (∏ i, (a i + b i)) ^ ((1 : ℝ) / n) := by
  let aNN : Fin n → NNReal := fun i => ⟨a i, (abnneg i).1⟩
  let bNN : Fin n → NNReal := fun i => ⟨b i, (abnneg i).2⟩
  have h := putnam_2003_a2_nnreal n hn aNN bNN
  have hR :
      ((∏ i, aNN i) ^ ((1 : ℝ) / n) : ℝ) +
      ((∏ i, bNN i) ^ ((1 : ℝ) / n) : ℝ) ≤
      ((∏ i, (aNN i + bNN i)) ^ ((1 : ℝ) / n) : ℝ) := by
    exact_mod_cast h
  have ea : ((∏ i, aNN i : NNReal) : ℝ) = ∏ i, a i := by
    rw [NNReal.coe_prod]
    rfl
  have eb : ((∏ i, bNN i : NNReal) : ℝ) = ∏ i, b i := by
    rw [NNReal.coe_prod]
    rfl
  have eab : ((∏ i, (aNN i + bNN i) : NNReal) : ℝ) = ∏ i, (a i + b i) := by
    rw [NNReal.coe_prod]
    exact Finset.prod_congr rfl (fun i _ => by rw [NNReal.coe_add]; rfl)
  have hR' := hR
  simp only [NNReal.coe_rpow, ea, eb, eab] at hR'
  exact hR'
