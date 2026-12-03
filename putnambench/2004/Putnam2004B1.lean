import Mathlib

open Nat Topology Filter

private noncomputable def putnam_2004_b1_factor (r : ℚ) : Polynomial ℤ :=
  Polynomial.C ((IsFractionRing.den ℤ r : ℤ)) * Polynomial.X -
    Polynomial.C (IsFractionRing.num ℤ r)

private lemma putnam_2004_b1_factor_primitive (r : ℚ) :
    (putnam_2004_b1_factor r).IsPrimitive := by
  have hden_ne : ((IsFractionRing.den ℤ r : ℤ)) ≠ 0 := by
    exact mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den ℤ r).2
  have hrel : IsRelPrime ((IsFractionRing.den ℤ r : ℤ)) (-(IsFractionRing.num ℤ r)) := by
    exact ((IsFractionRing.num_den_reduced ℤ r).symm).neg_right
  have hirr :
      Irreducible
        (Polynomial.C ((IsFractionRing.den ℤ r : ℤ)) * Polynomial.X +
          Polynomial.C (-(IsFractionRing.num ℤ r)) : Polynomial ℤ) := by
    exact Polynomial.irreducible_C_mul_X_add_C hden_ne hrel
  have hnd :
      (Polynomial.C ((IsFractionRing.den ℤ r : ℤ)) * Polynomial.X +
        Polynomial.C (-(IsFractionRing.num ℤ r)) : Polynomial ℤ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_linear hden_ne]
    norm_num
  simpa [putnam_2004_b1_factor, sub_eq_add_neg] using hirr.isPrimitive hnd

private lemma putnam_2004_b1_factor_map (r : ℚ) :
    Polynomial.map (Int.castRingHom ℚ) (putnam_2004_b1_factor r) =
      Polynomial.C (((IsFractionRing.den ℤ r : ℤ) : ℚ)) *
        (Polynomial.X - Polynomial.C r) := by
  set d : ℚ := ((IsFractionRing.den ℤ r : ℤ) : ℚ) with hd
  set a : ℚ := (IsFractionRing.num ℤ r : ℚ) with ha
  have hden_ne : d ≠ 0 := by
    rw [hd]
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den ℤ r).2)
  have hnumden : a / d = r := by
    rw [ha, hd]
    simpa using (IsFractionRing.mk'_num_den' ℤ r)
  rw [putnam_2004_b1_factor, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_C]
  change Polynomial.C d * Polynomial.X - Polynomial.C a =
    Polynomial.C d * (Polynomial.X - Polynomial.C r)
  rw [mul_sub]
  congr 1
  rw [← hnumden, ← Polynomial.C_mul]
  congr 1
  field_simp [hden_ne]

private lemma putnam_2004_b1_sum_eq_r_coeff
    (n i : ℕ) (P : Polynomial ℤ) (r : ℚ)
    (hnat : (P.map (Int.castRingHom ℚ)).natDegree = n)
    (hi : i < n) :
    (∑ j ∈ Finset.range (i + 1), (P.coeff (n - j) * r ^ (i + 1 - j))) =
      r * ((P.map (Int.castRingHom ℚ) /ₘ (Polynomial.X - Polynomial.C r)).coeff
        (n - (i + 1))) := by
  let g : ℕ → ℚ := fun l => (P.coeff l : ℚ) * r ^ (l - (n - i) + 1)
  have hk : n - (i + 1) + 1 = n - i := by omega
  have hIcoIcc : Finset.Ico (n - i) (n + 1) = Finset.Icc (n - i) n := by
    ext x
    simp
  have hreflect :
      (∑ j ∈ Finset.range (i + 1), g (n - j)) = ∑ l ∈ Finset.Icc (n - i) n, g l := by
    have h := Finset.sum_Ico_reflect g 0 (m := i + 1) (n := n) (by omega)
    have hlow : n + 1 - (i + 1) = n - i := by omega
    simpa [Nat.Ico_zero_eq_range, hlow, hIcoIcc] using h
  have htarget :
      (∑ j ∈ Finset.range (i + 1), g (n - j)) =
        ∑ j ∈ Finset.range (i + 1), (P.coeff (n - j) * r ^ (i + 1 - j)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : n - j - (n - i) + 1 = i + 1 - j := by omega
    simp [g, hpow]
  have hcoeff :
      r * ((P.map (Int.castRingHom ℚ) /ₘ (Polynomial.X - Polynomial.C r)).coeff
          (n - (i + 1))) =
        ∑ l ∈ Finset.Icc (n - i) n, g l := by
    rw [Polynomial.coeff_divByMonic_X_sub_C, hnat, hk]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro l hl
    simp [g, Polynomial.coeff_map, pow_succ]
    ring
  rw [← htarget, hreflect, hcoeff]

/--
Let $P(x)=c_nx^n+c_{n-1}x^{n-1}+\cdots+c_0$ be a polynomial with integer coefficients. Suppose that $r$ is a rational number such that $P(r)=0$. Show that the $n$ numbers $c_nr,\,c_nr^2+c_{n-1}r,\,c_nr^3+c_{n-1}r^2+c_{n-2}r,\dots,\,c_nr^n+c_{n-1}r^{n-1}+\cdots+c_1r$ are integers.
-/
theorem putnam_2004_b1
(n : ℕ)
(P : Polynomial ℤ)
(r : ℚ)
(Pdeg : P.degree = n)
(Preq0 : Polynomial.aeval r P = 0)
: ∀ i ∈ Finset.range n, ∃ m : ℤ, m = ∑ j ∈ Finset.range (i + 1), (P.coeff (n - j) * r ^ (i + 1 - j)) :=
by
  classical
  have hPne : P ≠ 0 := by
    intro h
    rw [h, Polynomial.degree_zero] at Pdeg
    cases Pdeg
  have hnat : P.natDegree = n := by
    exact Polynomial.natDegree_eq_of_degree_eq_some Pdeg
  have hnat_map : (P.map (Int.castRingHom ℚ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective P, hnat]
  have hroot : (P.map (Int.castRingHom ℚ)).IsRoot r := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using Preq0
  let L : Polynomial ℤ := putnam_2004_b1_factor r
  let dQ : ℚ := ((IsFractionRing.den ℤ r : ℤ) : ℚ)
  let aZ : ℤ := IsFractionRing.num ℤ r
  have hdQ_ne : dQ ≠ 0 := by
    dsimp [dQ]
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den ℤ r).2)
  have hL_prim : L.IsPrimitive := by
    simpa [L] using putnam_2004_b1_factor_primitive r
  have hL_map : Polynomial.map (Int.castRingHom ℚ) L =
      Polynomial.C dQ * (Polynomial.X - Polynomial.C r) := by
    simpa [L, dQ] using putnam_2004_b1_factor_map r
  have hLmap_dvd_Pmap : Polynomial.map (Int.castRingHom ℚ) L ∣
      P.map (Int.castRingHom ℚ) := by
    rw [hL_map]
    exact (Polynomial.C_mul_dvd hdQ_ne).2 (Polynomial.dvd_iff_isRoot.mpr hroot)
  have hcontent_ne : ((P.content : ℤ) : ℚ) ≠ 0 := by
    have hc : P.content ≠ 0 := by
      exact mt Polynomial.content_eq_zero_iff.mp hPne
    exact_mod_cast hc
  have hPmap_factor :
      P.map (Int.castRingHom ℚ) =
        Polynomial.C ((P.content : ℤ) : ℚ) *
          P.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [P.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, Polynomial.map_C]
    simp
  have hLmap_dvd_prim : Polynomial.map (Int.castRingHom ℚ) L ∣
      P.primPart.map (Int.castRingHom ℚ) := by
    rw [hPmap_factor] at hLmap_dvd_Pmap
    exact (Polynomial.dvd_C_mul hcontent_ne).1 hLmap_dvd_Pmap
  have hL_dvd_prim : L ∣ P.primPart := by
    exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast L P.primPart hL_prim
      (Polynomial.isPrimitive_primPart P)).2 hLmap_dvd_prim
  have hL_dvd_P : L ∣ P := by
    rw [P.eq_C_content_mul_primPart]
    exact dvd_mul_of_dvd_right hL_dvd_prim (Polynomial.C P.content)
  rcases hL_dvd_P with ⟨R, hR⟩
  have hPmap_eq :
      P.map (Int.castRingHom ℚ) =
        (Polynomial.X - Polynomial.C r) * (Polynomial.C dQ * R.map (Int.castRingHom ℚ)) := by
    rw [hR, Polynomial.map_mul, hL_map]
    ring
  have hquot :
      P.map (Int.castRingHom ℚ) /ₘ (Polynomial.X - Polynomial.C r) =
        Polynomial.C dQ * R.map (Int.castRingHom ℚ) := by
    rw [hPmap_eq]
    exact Polynomial.mul_divByMonic_cancel_left
      (Polynomial.C dQ * R.map (Int.castRingHom ℚ)) (Polynomial.monic_X_sub_C r)
  intro i hi
  have hi_lt : i < n := Finset.mem_range.mp hi
  let m : ℤ := aZ * R.coeff (n - (i + 1))
  refine ⟨m, ?_⟩
  have hsum := putnam_2004_b1_sum_eq_r_coeff n i P r hnat_map hi_lt
  have hnumden : ((aZ : ℚ) / dQ) = r := by
    simpa [aZ, dQ] using (IsFractionRing.mk'_num_den' ℤ r)
  rw [hsum, hquot, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  dsimp [m]
  rw [← hnumden]
  field_simp [hdQ_ne]
  norm_num
