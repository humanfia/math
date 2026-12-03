import Mathlib

open Set Nat Function Polynomial Complex

abbrev putnam_2007_b4_solution : ℕ → ℕ := fun n ↦ 2 ^ (n + 1)
-- fun n ↦ 2 ^ (n + 1)

private abbrev putnam_2007_b4_roots (n : ℕ) : Set ℂ :=
  (((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).rootSet ℂ)

private abbrev putnam_2007_b4_upper (n : ℕ) : Set ℂ :=
  {z | z ∈ putnam_2007_b4_roots n ∧ 0 < z.im}

private abbrev putnam_2007_b4_lower (n : ℕ) : Set ℂ :=
  {z | z ∈ putnam_2007_b4_roots n ∧ z.im < 0}

private noncomputable abbrev putnam_2007_b4_polyC (n : ℕ) : Polynomial ℂ :=
  (Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1

private lemma putnam_2007_b4_rootSet_card (n : ℕ) (hn : n > 0) :
    Fintype.card (putnam_2007_b4_roots n) = 2 * n := by
  let f : Polynomial ℂ := (Polynomial.X : Polynomial ℂ) ^ (2 * n) - Polynomial.C (-1 : ℂ)
  have hpos : 0 < 2 * n := by omega
  have hcast : ((2 * n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hsep : f.Separable := by
    simpa [f] using Polynomial.separable_X_pow_sub_C (F := ℂ) (-1 : ℂ) hcast (by norm_num)
  have hsplit : (Polynomial.map (algebraMap ℂ ℂ) f).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree (F := ℂ) (K := ℂ) (p := f) hsep hsplit
  have hnat : f.natDegree = 2 * n := by
    simpa [f, sub_eq_add_neg] using
      (Polynomial.natDegree_X_pow_add_C (R := ℂ) (n := 2 * n) (r := 1))
  calc
    Fintype.card (putnam_2007_b4_roots n) = f.natDegree := by
      simpa [putnam_2007_b4_roots, f, sub_eq_add_neg] using hcard
    _ = 2 * n := hnat

private lemma putnam_2007_b4_root_eval {n : ℕ} (hn : n > 0) {z : ℂ}
    (hz : z ∈ putnam_2007_b4_roots n) :
    z ^ (2 * n) + 1 = 0 := by
  have hpow : 2 * n ≠ 0 := by omega
  have hp : ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).Monic := by
    simpa using Polynomial.monic_X_pow_add_C (R := ℂ) (a := 1) hpow
  simpa [putnam_2007_b4_roots] using ((Polynomial.Monic.mem_rootSet (S := ℂ) hp).mp hz)

private lemma putnam_2007_b4_root_mem_of_eval {n : ℕ} (hn : n > 0) {z : ℂ}
    (hz : z ^ (2 * n) + 1 = 0) :
    z ∈ putnam_2007_b4_roots n := by
  have hpow : 2 * n ≠ 0 := by omega
  have hp : ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + 1).Monic := by
    simpa using Polynomial.monic_X_pow_add_C (R := ℂ) (a := 1) hpow
  exact (Polynomial.Monic.mem_rootSet (S := ℂ) hp).mpr
    (by simpa [putnam_2007_b4_roots] using hz)

private lemma putnam_2007_b4_root_im_ne_zero {n : ℕ} (hn : n > 0) {z : ℂ}
    (hz : z ∈ putnam_2007_b4_roots n) :
    z.im ≠ 0 := by
  intro hzim
  have hzreal : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hzim]
  have heval := putnam_2007_b4_root_eval hn hz
  rw [hzreal] at heval
  have hrealC : (((z.re) ^ (2 * n) + 1 : ℝ) : ℂ) = 0 := by
    simpa [Complex.ofReal_pow, Complex.ofReal_add] using heval
  have hreal : (z.re) ^ (2 * n) + 1 = (0 : ℝ) := Complex.ofReal_eq_zero.mp hrealC
  have hnonneg : 0 ≤ (z.re) ^ (2 * n) := by
    have hev : Even (2 * n) := by
      use n
      omega
    exact hev.pow_nonneg (z.re)
  linarith

private lemma putnam_2007_b4_root_conj {n : ℕ} (hn : n > 0) {z : ℂ}
    (hz : z ∈ putnam_2007_b4_roots n) :
    star z ∈ putnam_2007_b4_roots n := by
  apply putnam_2007_b4_root_mem_of_eval hn
  have heval := putnam_2007_b4_root_eval hn hz
  have hstar := congrArg star heval
  simpa using hstar

private lemma putnam_2007_b4_upper_lower_ncard_eq (n : ℕ) (hn : n > 0) :
    (putnam_2007_b4_upper n).ncard = (putnam_2007_b4_lower n).ncard := by
  classical
  refine Set.ncard_congr (fun z _hz => star z) ?_ ?_ ?_
  · intro z hz
    exact ⟨putnam_2007_b4_root_conj hn hz.1,
      by simpa [Complex.conj_im] using neg_lt_zero.mpr hz.2⟩
  · intro _z _w _hz _hw hzw
    simpa using congrArg star hzw
  · intro w hw
    refine ⟨star w, ?_, ?_⟩
    · exact ⟨putnam_2007_b4_root_conj hn hw.1,
        by simpa [Complex.conj_im] using neg_pos.mpr hw.2⟩
    · simp

private lemma putnam_2007_b4_roots_union_upper_lower (n : ℕ) (hn : n > 0) :
    putnam_2007_b4_roots n = putnam_2007_b4_upper n ∪ putnam_2007_b4_lower n := by
  ext z
  constructor
  · intro hz
    have hzim := putnam_2007_b4_root_im_ne_zero hn hz
    rcases lt_or_gt_of_ne hzim with hlt | hgt
    · exact Or.inr ⟨hz, hlt⟩
    · exact Or.inl ⟨hz, hgt⟩
  · intro hz
    rcases hz with hz | hz <;> exact hz.1

private lemma putnam_2007_b4_upper_lower_disjoint (n : ℕ) :
    Disjoint (putnam_2007_b4_upper n) (putnam_2007_b4_lower n) := by
  rw [Set.disjoint_left]
  intro _z hzU hzL
  linarith [hzU.2, hzL.2]

private lemma putnam_2007_b4_roots_ncard (n : ℕ) (hn : n > 0) :
    (putnam_2007_b4_roots n).ncard = 2 * n := by
  rw [Set.ncard_eq_toFinset_card']
  rw [Set.toFinset_card]
  exact putnam_2007_b4_rootSet_card n hn

private lemma putnam_2007_b4_upper_ncard (n : ℕ) (hn : n > 0) :
    (putnam_2007_b4_upper n).ncard = n := by
  have hroot := putnam_2007_b4_roots_ncard n hn
  have hsplit :
      (putnam_2007_b4_roots n).ncard =
        (putnam_2007_b4_upper n).ncard + (putnam_2007_b4_lower n).ncard := by
    rw [putnam_2007_b4_roots_union_upper_lower n hn,
      Set.ncard_union_eq (putnam_2007_b4_upper_lower_disjoint n)]
  have heq := putnam_2007_b4_upper_lower_ncard_eq n hn
  omega

private lemma putnam_2007_b4_upper_finite (n : ℕ) :
    (putnam_2007_b4_upper n).Finite := by
  exact (Polynomial.rootSet_finite (putnam_2007_b4_polyC n) ℂ).subset
    (by intro z hz; exact hz.1)

private noncomputable instance putnam_2007_b4_upper_fintype (n : ℕ) :
    Fintype (putnam_2007_b4_upper n) :=
  (putnam_2007_b4_upper_finite n).fintype

private lemma putnam_2007_b4_upper_card (n : ℕ) (hn : n > 0) :
    Fintype.card (putnam_2007_b4_upper n) = n := by
  have h := putnam_2007_b4_upper_ncard n hn
  rw [Set.ncard_eq_toFinset_card'] at h
  rw [Set.toFinset_card] at h
  exact h

private lemma putnam_2007_b4_polyC_monic (n : ℕ) (hn : n > 0) :
    (putnam_2007_b4_polyC n).Monic := by
  have hpow : 2 * n ≠ 0 := by omega
  simpa [putnam_2007_b4_polyC] using
    Polynomial.monic_X_pow_add_C (R := ℂ) (a := 1) hpow

private lemma putnam_2007_b4_polyC_natDegree (n : ℕ) :
    (putnam_2007_b4_polyC n).natDegree = 2 * n := by
  simpa [putnam_2007_b4_polyC] using
    (Polynomial.natDegree_X_pow_add_C (R := ℂ) (n := 2 * n) (r := 1))

private lemma putnam_2007_b4_polyC_separable (n : ℕ) (hn : n > 0) :
    (putnam_2007_b4_polyC n).Separable := by
  have hpos : 0 < 2 * n := by omega
  have hcast : ((2 * n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hpos)
  simpa [putnam_2007_b4_polyC, sub_eq_add_neg] using
    Polynomial.separable_X_pow_sub_C (F := ℂ) (-1 : ℂ) hcast (by norm_num)

private noncomputable def putnam_2007_b4_pairProd (n : ℕ) : Polynomial ℂ :=
  ∏ z : putnam_2007_b4_upper n,
    ((Polynomial.X - Polynomial.C (z : ℂ)) *
      (Polynomial.X - Polynomial.C (star (z : ℂ))))

private lemma putnam_2007_b4_pairFactor_monic (z : ℂ) :
    (((Polynomial.X : Polynomial ℂ) - Polynomial.C z) *
      (Polynomial.X - Polynomial.C (star z))).Monic :=
  (Polynomial.monic_X_sub_C z).mul (Polynomial.monic_X_sub_C (star z))

private lemma putnam_2007_b4_pairProd_monic (n : ℕ) :
    (putnam_2007_b4_pairProd n).Monic := by
  classical
  unfold putnam_2007_b4_pairProd
  exact Finset.prod_induction
    (fun z : putnam_2007_b4_upper n =>
      ((Polynomial.X - Polynomial.C (z : ℂ)) *
        (Polynomial.X - Polynomial.C (star (z : ℂ)))))
    (fun p : Polynomial ℂ => p.Monic)
    (fun _ _ hp hq => hp.mul hq)
    (monic_one)
    (by
      intro z _hz
      exact putnam_2007_b4_pairFactor_monic (z : ℂ))

private lemma putnam_2007_b4_pairFactor_natDegree (z : ℂ) :
    (((Polynomial.X : Polynomial ℂ) - Polynomial.C z) *
      (Polynomial.X - Polynomial.C (star z))).natDegree = 2 := by
  rw [(Polynomial.monic_X_sub_C z).natDegree_mul (Polynomial.monic_X_sub_C (star z))]
  simp

private lemma putnam_2007_b4_pairProd_natDegree (n : ℕ) (hn : n > 0) :
    (putnam_2007_b4_pairProd n).natDegree = 2 * n := by
  classical
  unfold putnam_2007_b4_pairProd
  rw [Polynomial.natDegree_prod]
  · simp_rw [putnam_2007_b4_pairFactor_natDegree]
    rw [Finset.sum_const, Finset.card_univ, putnam_2007_b4_upper_card n hn]
    simp [Nat.mul_comm]
  · intro z _hz
    exact (putnam_2007_b4_pairFactor_monic (z : ℂ)).ne_zero

private lemma putnam_2007_b4_root_pairProd_eval_zero {n : ℕ} (hn : n > 0) {z : ℂ}
    (hz : z ∈ putnam_2007_b4_roots n) :
    (putnam_2007_b4_pairProd n).eval z = 0 := by
  classical
  unfold putnam_2007_b4_pairProd
  rw [Polynomial.eval_prod]
  have hzim := putnam_2007_b4_root_im_ne_zero hn hz
  rcases lt_or_gt_of_ne hzim with hlt | hgt
  · let u : putnam_2007_b4_upper n :=
      ⟨star z, putnam_2007_b4_root_conj hn hz,
        by simpa [Complex.conj_im] using neg_pos.mpr hlt⟩
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by
      simp [u, Polynomial.eval_mul])
  · let u : putnam_2007_b4_upper n := ⟨z, hz, hgt⟩
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by
      simp [u, Polynomial.eval_mul])

private lemma putnam_2007_b4_pairProd_eq_polyC (n : ℕ) (hn : n > 0) :
    putnam_2007_b4_pairProd n = putnam_2007_b4_polyC n := by
  classical
  have hsplit : (putnam_2007_b4_polyC n).Splits := IsAlgClosed.splits _
  have hpoly_ne : putnam_2007_b4_polyC n ≠ 0 :=
    (putnam_2007_b4_polyC_monic n hn).ne_zero
  have hpair_ne : putnam_2007_b4_pairProd n ≠ 0 :=
    (putnam_2007_b4_pairProd_monic n).ne_zero
  have hnodup : (putnam_2007_b4_polyC n).roots.Nodup :=
    Polynomial.nodup_roots (putnam_2007_b4_polyC_separable n hn)
  have hsubset : (putnam_2007_b4_polyC n).roots ⊆ (putnam_2007_b4_pairProd n).roots := by
    intro z hz
    have hzroot : z ∈ putnam_2007_b4_roots n := by
      have hz0 : (putnam_2007_b4_polyC n).eval z = 0 :=
        (Polynomial.mem_roots hpoly_ne).mp hz
      exact putnam_2007_b4_root_mem_of_eval hn (by
        simpa [putnam_2007_b4_polyC] using hz0)
    exact (Polynomial.mem_roots hpair_ne).mpr
      (by
        rw [Polynomial.IsRoot.def]
        exact putnam_2007_b4_root_pairProd_eval_zero hn hzroot)
  have hle : (putnam_2007_b4_polyC n).roots ≤ (putnam_2007_b4_pairProd n).roots :=
    (Multiset.le_iff_subset hnodup).mpr hsubset
  have hdvd : putnam_2007_b4_polyC n ∣ putnam_2007_b4_pairProd n :=
    hsplit.dvd_of_roots_le_roots hpoly_ne hle
  have hdeg : (putnam_2007_b4_pairProd n).natDegree ≤ (putnam_2007_b4_polyC n).natDegree := by
    rw [putnam_2007_b4_pairProd_natDegree n hn, putnam_2007_b4_polyC_natDegree n]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (putnam_2007_b4_polyC_monic n hn) (putnam_2007_b4_pairProd_monic n) hdvd hdeg

private def putnam_2007_b4_selectedRoot {n : ℕ}
    (z : putnam_2007_b4_upper n) (b : Bool) : ℂ :=
  if b then (z : ℂ) else star (z : ℂ)

private noncomputable def putnam_2007_b4_choiceCore (n : ℕ)
    (choice : putnam_2007_b4_upper n → Bool) : Polynomial ℂ :=
  ∏ z : putnam_2007_b4_upper n,
    (Polynomial.X - Polynomial.C (putnam_2007_b4_selectedRoot z (choice z)))

private noncomputable def putnam_2007_b4_choicePoly (n : ℕ)
    (sgn : Bool) (choice : putnam_2007_b4_upper n → Bool) : Polynomial ℂ :=
  Polynomial.C (if sgn then (1 : ℂ) else -1) *
    putnam_2007_b4_choiceCore n choice

private lemma putnam_2007_b4_choiceCore_monic (n : ℕ)
    (choice : putnam_2007_b4_upper n → Bool) :
    (putnam_2007_b4_choiceCore n choice).Monic := by
  classical
  unfold putnam_2007_b4_choiceCore
  exact Finset.prod_induction
    (fun z : putnam_2007_b4_upper n =>
      Polynomial.X - Polynomial.C (putnam_2007_b4_selectedRoot z (choice z)))
    (fun p : Polynomial ℂ => p.Monic)
    (fun _ _ hp hq => hp.mul hq)
    (monic_one)
    (by
      intro z _hz
      exact Polynomial.monic_X_sub_C _)

private lemma putnam_2007_b4_choiceCore_natDegree (n : ℕ) (hn : n > 0)
    (choice : putnam_2007_b4_upper n → Bool) :
    (putnam_2007_b4_choiceCore n choice).natDegree = n := by
  classical
  unfold putnam_2007_b4_choiceCore
  rw [Polynomial.natDegree_prod]
  · simp_rw [Polynomial.natDegree_X_sub_C]
    rw [Finset.sum_const, Finset.card_univ, putnam_2007_b4_upper_card n hn]
    simp
  · intro z _hz
    exact (Polynomial.monic_X_sub_C
      (putnam_2007_b4_selectedRoot z (choice z))).ne_zero

private lemma putnam_2007_b4_choicePoly_natDegree (n : ℕ) (hn : n > 0)
    (sgn : Bool) (choice : putnam_2007_b4_upper n → Bool) :
    (putnam_2007_b4_choicePoly n sgn choice).natDegree = n := by
  unfold putnam_2007_b4_choicePoly
  have hsgn : (if sgn then (1 : ℂ) else -1) ≠ 0 := by
    cases sgn <;> norm_num
  rw [Polynomial.natDegree_C_mul hsgn, putnam_2007_b4_choiceCore_natDegree n hn]

private lemma putnam_2007_b4_choicePoly_coeff_natDegree (n : ℕ) (hn : n > 0)
    (sgn : Bool) (choice : putnam_2007_b4_upper n → Bool) :
    (putnam_2007_b4_choicePoly n sgn choice).coeff n =
      if sgn then (1 : ℂ) else -1 := by
  let A := putnam_2007_b4_choicePoly n sgn choice
  have hnat : A.natDegree = n := putnam_2007_b4_choicePoly_natDegree n hn sgn choice
  calc
    A.coeff n = A.coeff A.natDegree := by rw [hnat]
    _ = A.leadingCoeff := rfl
    _ = if sgn then (1 : ℂ) else -1 := by
      dsimp [A, putnam_2007_b4_choicePoly]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (putnam_2007_b4_choiceCore_monic n choice).leadingCoeff]
      ring

private lemma putnam_2007_b4_choicePoly_mul_star (n : ℕ)
    (sgn : Bool) (choice : putnam_2007_b4_upper n → Bool) :
    putnam_2007_b4_choicePoly n sgn choice *
        (putnam_2007_b4_choicePoly n sgn choice).map (starRingEnd ℂ) =
      putnam_2007_b4_pairProd n := by
  classical
  unfold putnam_2007_b4_choicePoly putnam_2007_b4_choiceCore putnam_2007_b4_pairProd
  have hpair :
      (∏ z : putnam_2007_b4_upper n,
          (Polynomial.X - Polynomial.C (putnam_2007_b4_selectedRoot z (choice z)))) *
        (∏ z : putnam_2007_b4_upper n,
          (Polynomial.X -
            Polynomial.C ((starRingEnd ℂ) (putnam_2007_b4_selectedRoot z (choice z))))) =
        ∏ z : putnam_2007_b4_upper n,
          ((Polynomial.X - Polynomial.C (z : ℂ)) *
            (Polynomial.X - Polynomial.C (star (z : ℂ)))) := by
    calc
      (∏ z : putnam_2007_b4_upper n,
          (Polynomial.X - Polynomial.C (putnam_2007_b4_selectedRoot z (choice z)))) *
        (∏ z : putnam_2007_b4_upper n,
          (Polynomial.X -
            Polynomial.C ((starRingEnd ℂ) (putnam_2007_b4_selectedRoot z (choice z))))) =
        ∏ z : putnam_2007_b4_upper n,
          ((Polynomial.X - Polynomial.C (putnam_2007_b4_selectedRoot z (choice z))) *
            (Polynomial.X -
              Polynomial.C ((starRingEnd ℂ) (putnam_2007_b4_selectedRoot z (choice z))))) := by
        simpa using
          (Finset.prod_mul_distrib
            (s := (Finset.univ : Finset (putnam_2007_b4_upper n)))
            (f := fun z : putnam_2007_b4_upper n =>
              Polynomial.X - Polynomial.C (putnam_2007_b4_selectedRoot z (choice z)))
            (g := fun z : putnam_2007_b4_upper n =>
              Polynomial.X -
                Polynomial.C ((starRingEnd ℂ) (putnam_2007_b4_selectedRoot z (choice z))))).symm
      _ = ∏ z : putnam_2007_b4_upper n,
            ((Polynomial.X - Polynomial.C (z : ℂ)) *
              (Polynomial.X - Polynomial.C (star (z : ℂ)))) := by
        refine Finset.prod_congr rfl ?_
        intro z _hz
        unfold putnam_2007_b4_selectedRoot
        by_cases h : choice z
        · simp [h]
        · simp [h, mul_comm]
  cases sgn <;>
    simpa [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Finset.prod_mul_distrib] using hpair

private lemma putnam_2007_b4_choicePoly_mul_star_polyC (n : ℕ) (hn : n > 0)
    (sgn : Bool) (choice : putnam_2007_b4_upper n → Bool) :
    putnam_2007_b4_choicePoly n sgn choice *
        (putnam_2007_b4_choicePoly n sgn choice).map (starRingEnd ℂ) =
      putnam_2007_b4_polyC n := by
  rw [putnam_2007_b4_choicePoly_mul_star, putnam_2007_b4_pairProd_eq_polyC n hn]

private noncomputable def putnam_2007_b4_rePoly (A : Polynomial ℂ) : Polynomial ℝ :=
  Polynomial.ofFinsupp ((Finsupp.mapRange.addMonoidHom Complex.reAddGroupHom) A.toFinsupp)

private noncomputable def putnam_2007_b4_imPoly (A : Polynomial ℂ) : Polynomial ℝ :=
  Polynomial.ofFinsupp ((Finsupp.mapRange.addMonoidHom Complex.imAddGroupHom) A.toFinsupp)

private lemma putnam_2007_b4_coeff_rePoly (A : Polynomial ℂ) (k : ℕ) :
    (putnam_2007_b4_rePoly A).coeff k = (A.coeff k).re := by
  rw [putnam_2007_b4_rePoly, Polynomial.coeff_ofFinsupp]
  simp [Polynomial.toFinsupp_apply]

private lemma putnam_2007_b4_coeff_imPoly (A : Polynomial ℂ) (k : ℕ) :
    (putnam_2007_b4_imPoly A).coeff k = (A.coeff k).im := by
  rw [putnam_2007_b4_imPoly, Polynomial.coeff_ofFinsupp]
  simp [Polynomial.toFinsupp_apply]

private lemma putnam_2007_b4_map_re_im (A : Polynomial ℂ) :
    (putnam_2007_b4_rePoly A).map Complex.ofRealHom +
      Polynomial.C Complex.I * (putnam_2007_b4_imPoly A).map Complex.ofRealHom = A := by
  ext k
  simp [putnam_2007_b4_coeff_rePoly, putnam_2007_b4_coeff_imPoly]
  simpa [mul_comm] using (Complex.re_add_im (A.coeff k))

private lemma putnam_2007_b4_map_star_re_im (A : Polynomial ℂ) :
    A.map (starRingEnd ℂ) =
      (putnam_2007_b4_rePoly A).map Complex.ofRealHom -
        Polynomial.C Complex.I * (putnam_2007_b4_imPoly A).map Complex.ofRealHom := by
  rw [← putnam_2007_b4_map_re_im A]
  ext k
  simp [putnam_2007_b4_coeff_rePoly, putnam_2007_b4_coeff_imPoly, Complex.conj_I]
  ring

private lemma putnam_2007_b4_C_I_sq :
    (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
  rw [pow_two, ← Polynomial.C_mul]
  simp [Complex.I_mul_I]

private lemma putnam_2007_b4_re_im_mul_star (A : Polynomial ℂ) :
    ((putnam_2007_b4_rePoly A) ^ 2 + (putnam_2007_b4_imPoly A) ^ 2).map
        Complex.ofRealHom =
      A * A.map (starRingEnd ℂ) := by
  let P : Polynomial ℂ := (putnam_2007_b4_rePoly A).map Complex.ofRealHom
  let Q : Polynomial ℂ := (putnam_2007_b4_imPoly A).map Complex.ofRealHom
  have hA : A = P + Polynomial.C Complex.I * Q := by
    dsimp [P, Q]
    exact (putnam_2007_b4_map_re_im A).symm
  have hstar : A.map (starRingEnd ℂ) = P - Polynomial.C Complex.I * Q := by
    dsimp [P, Q]
    exact putnam_2007_b4_map_star_re_im A
  conv_rhs => rw [hstar, hA]
  dsimp [P, Q]
  simp [Polynomial.map_add, Polynomial.map_pow]
  ring_nf
  rw [putnam_2007_b4_C_I_sq]
  ring

private lemma putnam_2007_b4_eval_map_star (A : Polynomial ℂ) (z : ℂ) :
    (A.map (starRingEnd ℂ)).eval z = star (A.eval (star z)) := by
  rw [Polynomial.eval_map]
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.eval_monomial, mul_comm]

private lemma putnam_2007_b4_selectedRoot_injective {n : ℕ}
    (choice : putnam_2007_b4_upper n → Bool) :
    Function.Injective (fun z : putnam_2007_b4_upper n =>
      putnam_2007_b4_selectedRoot z (choice z)) := by
  intro z w h
  unfold putnam_2007_b4_selectedRoot at h
  by_cases hz : choice z <;> by_cases hw : choice w <;> simp [hz, hw] at h
  · exact Subtype.ext h
  · exfalso
    have him := congrArg Complex.im h
    have hzpos : 0 < (z : ℂ).im := z.property.2
    have hwpos : 0 < (w : ℂ).im := w.property.2
    simp [Complex.conj_im] at him
    linarith
  · exfalso
    have him := congrArg Complex.im h
    have hzpos : 0 < (z : ℂ).im := z.property.2
    have hwpos : 0 < (w : ℂ).im := w.property.2
    simp [Complex.conj_im] at him
    linarith
  · exact Subtype.ext (star_injective h)

private lemma putnam_2007_b4_selectedRoot_eq_upper {n : ℕ}
    (u z : putnam_2007_b4_upper n) {b : Bool}
    (h : putnam_2007_b4_selectedRoot u b = (z : ℂ)) :
    u = z ∧ b = true := by
  cases b
  · exfalso
    have him := congrArg Complex.im h
    have hupos : 0 < (u : ℂ).im := u.property.2
    have hzpos : 0 < (z : ℂ).im := z.property.2
    simp [putnam_2007_b4_selectedRoot, Complex.conj_im] at him
    linarith
  · exact ⟨Subtype.ext (by simpa [putnam_2007_b4_selectedRoot] using h), rfl⟩

private lemma putnam_2007_b4_choiceCore_eval_upper_eq_zero_iff (n : ℕ)
    (choice : putnam_2007_b4_upper n → Bool) (z : putnam_2007_b4_upper n) :
    (putnam_2007_b4_choiceCore n choice).eval (z : ℂ) = 0 ↔ choice z = true := by
  classical
  unfold putnam_2007_b4_choiceCore
  rw [Polynomial.eval_prod]
  constructor
  · intro h
    rw [Finset.prod_eq_zero_iff] at h
    rcases h with ⟨u, _hu, hu⟩
    have hsub :
        (z : ℂ) - putnam_2007_b4_selectedRoot u (choice u) = 0 := by
      simpa [Polynomial.eval_sub] using hu
    have heq : putnam_2007_b4_selectedRoot u (choice u) = (z : ℂ) :=
      (sub_eq_zero.mp hsub).symm
    have hu := putnam_2007_b4_selectedRoot_eq_upper u z heq
    simpa [hu.1] using hu.2
  · intro hz
    exact Finset.prod_eq_zero (Finset.mem_univ z) (by
      simp [Polynomial.eval_sub, putnam_2007_b4_selectedRoot, hz])

private lemma putnam_2007_b4_choicePoly_eval_upper_eq_zero_iff (n : ℕ)
    (sgn : Bool) (choice : putnam_2007_b4_upper n → Bool)
    (z : putnam_2007_b4_upper n) :
    (putnam_2007_b4_choicePoly n sgn choice).eval (z : ℂ) = 0 ↔
      choice z = true := by
  unfold putnam_2007_b4_choicePoly
  rw [Polynomial.eval_mul]
  have hsgn :
      Polynomial.eval (z : ℂ)
          (Polynomial.C (if sgn then (1 : ℂ) else -1)) ≠ 0 := by
    cases sgn <;> simp
  constructor
  · intro h
    exact (putnam_2007_b4_choiceCore_eval_upper_eq_zero_iff n choice z).mp
      ((eq_zero_or_eq_zero_of_mul_eq_zero h).resolve_left hsgn)
  · intro hz
    exact mul_eq_zero_of_right _ <|
      (putnam_2007_b4_choiceCore_eval_upper_eq_zero_iff n choice z).mpr hz

private lemma putnam_2007_b4_choiceCore_roots (n : ℕ)
    (choice : putnam_2007_b4_upper n → Bool) :
    (putnam_2007_b4_choiceCore n choice).roots =
      (Finset.univ.val.map fun z : putnam_2007_b4_upper n =>
        putnam_2007_b4_selectedRoot z (choice z)) := by
  classical
  unfold putnam_2007_b4_choiceCore
  rw [Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr (by
      intro z _hz
      exact Polynomial.X_sub_C_ne_zero _)

private lemma putnam_2007_b4_choiceCore_dvd_of_isRoot {n : ℕ}
    {A : Polynomial ℂ} (hA : A ≠ 0)
    (choice : putnam_2007_b4_upper n → Bool)
    (hroot : ∀ z : putnam_2007_b4_upper n,
      A.IsRoot (putnam_2007_b4_selectedRoot z (choice z))) :
    putnam_2007_b4_choiceCore n choice ∣ A := by
  classical
  have hroots := putnam_2007_b4_choiceCore_roots n choice
  have hnodup : (putnam_2007_b4_choiceCore n choice).roots.Nodup := by
    rw [hroots]
    exact (Finset.univ : Finset (putnam_2007_b4_upper n)).nodup.map
      (putnam_2007_b4_selectedRoot_injective choice)
  have hsubset : (putnam_2007_b4_choiceCore n choice).roots ⊆ A.roots := by
    intro x hx
    rw [hroots] at hx
    rcases Multiset.mem_map.mp hx with ⟨z, _hz, rfl⟩
    exact (Polynomial.mem_roots hA).mpr (hroot z)
  have hle : (putnam_2007_b4_choiceCore n choice).roots ≤ A.roots :=
    (Multiset.le_iff_subset hnodup).mpr hsubset
  exact (IsAlgClosed.splits (putnam_2007_b4_choiceCore n choice)).dvd_of_roots_le_roots
    (putnam_2007_b4_choiceCore_monic n choice).ne_zero hle

private noncomputable def putnam_2007_b4_complexPoly
    (P Q : Polynomial ℝ) : Polynomial ℂ :=
  P.map Complex.ofRealHom + Polynomial.C Complex.I * Q.map Complex.ofRealHom

private lemma putnam_2007_b4_rePoly_complexPoly (P Q : Polynomial ℝ) :
    putnam_2007_b4_rePoly (putnam_2007_b4_complexPoly P Q) = P := by
  ext k
  simp [putnam_2007_b4_complexPoly, putnam_2007_b4_coeff_rePoly]

private lemma putnam_2007_b4_imPoly_complexPoly (P Q : Polynomial ℝ) :
    putnam_2007_b4_imPoly (putnam_2007_b4_complexPoly P Q) = Q := by
  ext k
  simp [putnam_2007_b4_complexPoly, putnam_2007_b4_coeff_imPoly]

private lemma putnam_2007_b4_complexPoly_map_star (P Q : Polynomial ℝ) :
    (putnam_2007_b4_complexPoly P Q).map (starRingEnd ℂ) =
      P.map Complex.ofRealHom - Polynomial.C Complex.I * Q.map Complex.ofRealHom := by
  ext k
  simp [putnam_2007_b4_complexPoly, Complex.conj_I]
  ring

private lemma putnam_2007_b4_complexPoly_mul_star (P Q : Polynomial ℝ) :
    putnam_2007_b4_complexPoly P Q *
        (putnam_2007_b4_complexPoly P Q).map (starRingEnd ℂ) =
      (P ^ 2 + Q ^ 2).map Complex.ofRealHom := by
  rw [putnam_2007_b4_complexPoly_map_star]
  unfold putnam_2007_b4_complexPoly
  simp [Polynomial.map_add, Polynomial.map_pow]
  ring_nf
  rw [putnam_2007_b4_C_I_sq]
  ring

private noncomputable def putnam_2007_b4_choicePair (n : ℕ)
    (sgn : Bool) (choice : putnam_2007_b4_upper n → Bool) :
    Polynomial ℝ × Polynomial ℝ :=
  (putnam_2007_b4_rePoly (putnam_2007_b4_choicePoly n sgn choice),
    putnam_2007_b4_imPoly (putnam_2007_b4_choicePoly n sgn choice))

private lemma putnam_2007_b4_rePoly_natDegree_le (A : Polynomial ℂ) :
    (putnam_2007_b4_rePoly A).natDegree ≤ A.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [putnam_2007_b4_coeff_rePoly, Polynomial.coeff_eq_zero_of_natDegree_lt hN]
  simp

private lemma putnam_2007_b4_imPoly_natDegree_le (A : Polynomial ℂ) :
    (putnam_2007_b4_imPoly A).natDegree ≤ A.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [putnam_2007_b4_coeff_imPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hN]
  simp

private lemma putnam_2007_b4_choicePair_mem (n : ℕ) (hn : n > 0)
    (sgn : Bool) (choice : putnam_2007_b4_upper n → Bool) :
    putnam_2007_b4_choicePair n sgn choice ∈
      {(P, Q) : (Polynomial ℝ) × (Polynomial ℝ) |
        P ^ 2 + Q ^ 2 = Polynomial.X ^ (2 * n) + 1 ∧ P.degree > Q.degree} := by
  classical
  let A := putnam_2007_b4_choicePoly n sgn choice
  constructor
  · change
      putnam_2007_b4_rePoly A ^ 2 + putnam_2007_b4_imPoly A ^ 2 =
        Polynomial.X ^ (2 * n) + 1
    have hmap :
        (putnam_2007_b4_rePoly A ^ 2 + putnam_2007_b4_imPoly A ^ 2).map
            Complex.ofRealHom =
          ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1).map Complex.ofRealHom := by
      calc
        (putnam_2007_b4_rePoly A ^ 2 + putnam_2007_b4_imPoly A ^ 2).map
            Complex.ofRealHom =
            A * A.map (starRingEnd ℂ) := putnam_2007_b4_re_im_mul_star A
        _ = putnam_2007_b4_polyC n := by
            dsimp [A]
            exact putnam_2007_b4_choicePoly_mul_star_polyC n hn sgn choice
        _ = ((Polynomial.X : Polynomial ℝ) ^ (2 * n) + 1).map Complex.ofRealHom := by
            simp [putnam_2007_b4_polyC, Polynomial.map_add, Polynomial.map_pow]
    exact (Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective) hmap
  · change (putnam_2007_b4_rePoly A).degree > (putnam_2007_b4_imPoly A).degree
    have hAnat : A.natDegree = n := putnam_2007_b4_choicePoly_natDegree n hn sgn choice
    have hrele : (putnam_2007_b4_rePoly A).natDegree ≤ n := by
      simpa [hAnat] using putnam_2007_b4_rePoly_natDegree_le A
    have hrecoeff : (putnam_2007_b4_rePoly A).coeff n ≠ 0 := by
      rw [putnam_2007_b4_coeff_rePoly]
      have hcoeff := putnam_2007_b4_choicePoly_coeff_natDegree n hn sgn choice
      rw [hcoeff]
      cases sgn <;> norm_num
    have hrenat : (putnam_2007_b4_rePoly A).natDegree = n :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hrele hrecoeff
    have hrene : putnam_2007_b4_rePoly A ≠ 0 := by
      intro hzero
      rw [hzero] at hrecoeff
      simp at hrecoeff
    have hredeg : (putnam_2007_b4_rePoly A).degree = n :=
      (Polynomial.degree_eq_iff_natDegree_eq hrene).mpr hrenat
    have himdeg : (putnam_2007_b4_imPoly A).degree < (n : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [putnam_2007_b4_coeff_imPoly]
      by_cases hmn : m = n
      · subst m
        have hcoeff := putnam_2007_b4_choicePoly_coeff_natDegree n hn sgn choice
        rw [hcoeff]
        cases sgn <;> simp
      · have hlt : A.natDegree < m := by
          rw [hAnat]
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        simp
    rw [hredeg]
    exact himdeg

private lemma putnam_2007_b4_choicePair_injective (n : ℕ) (hn : n > 0) :
    Function.Injective
      (fun sc : Bool × (putnam_2007_b4_upper n → Bool) =>
        putnam_2007_b4_choicePair n sc.1 sc.2) := by
  classical
  intro sc tc hpair
  rcases sc with ⟨sgn₁, choice₁⟩
  rcases tc with ⟨sgn₂, choice₂⟩
  have hA :
      putnam_2007_b4_choicePoly n sgn₁ choice₁ =
        putnam_2007_b4_choicePoly n sgn₂ choice₂ := by
    have hmap := congrArg
      (fun pq : Polynomial ℝ × Polynomial ℝ =>
        putnam_2007_b4_complexPoly pq.1 pq.2) hpair
    simpa [putnam_2007_b4_choicePair, putnam_2007_b4_complexPoly,
      putnam_2007_b4_map_re_im] using hmap
  have hsgn : sgn₁ = sgn₂ := by
    have hcoeff := congrArg (fun A : Polynomial ℂ => A.coeff n) hA
    change (putnam_2007_b4_choicePoly n sgn₁ choice₁).coeff n =
      (putnam_2007_b4_choicePoly n sgn₂ choice₂).coeff n at hcoeff
    rw [putnam_2007_b4_choicePoly_coeff_natDegree n hn sgn₁ choice₁,
      putnam_2007_b4_choicePoly_coeff_natDegree n hn sgn₂ choice₂] at hcoeff
    cases sgn₁ <;> cases sgn₂
    · rfl
    · norm_num at hcoeff
    · norm_num at hcoeff
    · rfl
  have hchoice : choice₁ = choice₂ := by
    funext z
    have heval := congrArg (fun A : Polynomial ℂ => A.eval (z : ℂ)) hA
    change (putnam_2007_b4_choicePoly n sgn₁ choice₁).eval (z : ℂ) =
      (putnam_2007_b4_choicePoly n sgn₂ choice₂).eval (z : ℂ) at heval
    cases h₁ : choice₁ z <;> cases h₂ : choice₂ z
    · rfl
    · exfalso
      have hz₂ :
          (putnam_2007_b4_choicePoly n sgn₂ choice₂).eval (z : ℂ) = 0 :=
        (putnam_2007_b4_choicePoly_eval_upper_eq_zero_iff n sgn₂ choice₂ z).mpr h₂
      have hz₁ :
          (putnam_2007_b4_choicePoly n sgn₁ choice₁).eval (z : ℂ) = 0 := by
        exact heval.trans hz₂
      have htrue :=
        (putnam_2007_b4_choicePoly_eval_upper_eq_zero_iff n sgn₁ choice₁ z).mp hz₁
      simp [h₁] at htrue
    · exfalso
      have hz₁ :
          (putnam_2007_b4_choicePoly n sgn₁ choice₁).eval (z : ℂ) = 0 :=
        (putnam_2007_b4_choicePoly_eval_upper_eq_zero_iff n sgn₁ choice₁ z).mpr h₁
      have hz₂ :
          (putnam_2007_b4_choicePoly n sgn₂ choice₂).eval (z : ℂ) = 0 := by
        exact heval.symm.trans hz₁
      have htrue :=
        (putnam_2007_b4_choicePoly_eval_upper_eq_zero_iff n sgn₂ choice₂ z).mp hz₂
      simp [h₂] at htrue
    · rfl
  subst sgn₂
  subst choice₂
  rfl

private lemma putnam_2007_b4_eq_choicePoly_of_roots (n : ℕ) (hn : n > 0)
    {A : Polynomial ℂ} (sgn : Bool)
    (choice : putnam_2007_b4_upper n → Bool)
    (hAnat : A.natDegree = n)
    (hlc : A.leadingCoeff = if sgn then (1 : ℂ) else -1)
    (hroot : ∀ z : putnam_2007_b4_upper n,
      A.IsRoot (putnam_2007_b4_selectedRoot z (choice z))) :
    A = putnam_2007_b4_choicePoly n sgn choice := by
  classical
  have hA : A ≠ 0 := by
    intro hzero
    have hlead : A.leadingCoeff = 0 := by simp [hzero]
    rw [hlc] at hlead
    cases sgn <;> norm_num at hlead
  have hdvd := putnam_2007_b4_choiceCore_dvd_of_isRoot hA choice hroot
  have hdeg : A.natDegree ≤ (putnam_2007_b4_choiceCore n choice).natDegree := by
    rw [hAnat, putnam_2007_b4_choiceCore_natDegree n hn choice]
  have hAeq := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (putnam_2007_b4_choiceCore_monic n choice) hdvd hdeg
  rw [hAeq, hlc, putnam_2007_b4_choicePoly]

private lemma putnam_2007_b4_selectedRoot_isRoot_of_mul_star {n : ℕ}
    (hn : n > 0) {A : Polynomial ℂ}
    (hmul : A * A.map (starRingEnd ℂ) = putnam_2007_b4_polyC n)
    (z : putnam_2007_b4_upper n) :
    A.IsRoot
      (putnam_2007_b4_selectedRoot z
        (decide (A.eval (z : ℂ) = 0))) := by
  classical
  have hzpoly : (putnam_2007_b4_polyC n).eval (z : ℂ) = 0 := by
    have hz := putnam_2007_b4_root_eval hn z.property.1
    simpa [putnam_2007_b4_polyC] using hz
  have hzprod : (A * A.map (starRingEnd ℂ)).eval (z : ℂ) = 0 := by
    rw [hmul]
    exact hzpoly
  rw [Polynomial.eval_mul] at hzprod
  by_cases hAz : A.eval (z : ℂ) = 0
  · rw [Polynomial.IsRoot.def]
    simp [putnam_2007_b4_selectedRoot, hAz]
  · have hstarEval : (A.map (starRingEnd ℂ)).eval (z : ℂ) = 0 :=
      (eq_zero_or_eq_zero_of_mul_eq_zero hzprod).resolve_left hAz
    have hzconj : A.eval (star (z : ℂ)) = 0 := by
      rw [putnam_2007_b4_eval_map_star A (z : ℂ)] at hstarEval
      exact star_eq_zero.mp hstarEval
    rw [Polynomial.IsRoot.def]
    simp only [putnam_2007_b4_selectedRoot, hAz]
    simpa using hzconj

private lemma putnam_2007_b4_natDegree_of_mul_star_eq_polyC {n : ℕ}
    (hn : n > 0) {A : Polynomial ℂ}
    (hmul : A * A.map (starRingEnd ℂ) = putnam_2007_b4_polyC n) :
    A.natDegree = n := by
  have hpoly_ne : putnam_2007_b4_polyC n ≠ 0 :=
    (putnam_2007_b4_polyC_monic n hn).ne_zero
  have hA : A ≠ 0 := by
    intro hzero
    exact hpoly_ne (by simpa [hzero] using hmul.symm)
  have hAstar : A.map (starRingEnd ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective (starRingEnd ℂ))).mpr hA
  have hdeg := Polynomial.natDegree_mul hA hAstar
  rw [hmul, putnam_2007_b4_polyC_natDegree n,
    Polynomial.natDegree_map (starRingEnd ℂ)] at hdeg
  omega

private lemma putnam_2007_b4_complexPoly_degree_eq_left
    {P Q : Polynomial ℝ} (hdeg : P.degree > Q.degree) :
    (putnam_2007_b4_complexPoly P Q).degree = P.degree := by
  have hPmap : (P.map Complex.ofRealHom).degree = P.degree :=
    Polynomial.degree_map P Complex.ofRealHom
  have hQmap : (Q.map Complex.ofRealHom).degree = Q.degree :=
    Polynomial.degree_map Q Complex.ofRealHom
  have hIQ :
      (Polynomial.C Complex.I * Q.map Complex.ofRealHom).degree =
        (Q.map Complex.ofRealHom).degree := by
    exact Polynomial.degree_C_mul (p := Q.map Complex.ofRealHom) Complex.I_ne_zero
  unfold putnam_2007_b4_complexPoly
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact hPmap
  · rw [hIQ, hQmap, hPmap]
    exact hdeg

private lemma putnam_2007_b4_complexPoly_leadingCoeff_eq_left
    {P Q : Polynomial ℝ} {n : ℕ}
    (hAnat : (putnam_2007_b4_complexPoly P Q).natDegree = n)
    (hPdeg : P.degree = (n : WithBot ℕ))
    (hQdeg : Q.degree < (n : WithBot ℕ)) :
    (putnam_2007_b4_complexPoly P Q).leadingCoeff =
      (P.leadingCoeff : ℂ) := by
  have hPne : P ≠ 0 := by
    intro hzero
    rw [hzero] at hPdeg
    simp at hPdeg
  have hPnat : P.natDegree = n :=
    (Polynomial.degree_eq_iff_natDegree_eq hPne).mp hPdeg
  have hQcoeff : Q.coeff n = 0 :=
    (Polynomial.degree_lt_iff_coeff_zero Q n).mp hQdeg n le_rfl
  calc
    (putnam_2007_b4_complexPoly P Q).leadingCoeff =
        (putnam_2007_b4_complexPoly P Q).coeff n := by
          rw [Polynomial.leadingCoeff, hAnat]
    _ = (P.coeff n : ℂ) := by
          simp [putnam_2007_b4_complexPoly, hQcoeff]
    _ = (P.leadingCoeff : ℂ) := by
          rw [Polynomial.leadingCoeff, hPnat]

private lemma putnam_2007_b4_mem_range_choicePair (n : ℕ) (hn : n > 0)
    {P Q : Polynomial ℝ}
    (hsol :
      P ^ 2 + Q ^ 2 = Polynomial.X ^ (2 * n) + 1 ∧ P.degree > Q.degree) :
    (P, Q) ∈ Set.range
      (fun sc : Bool × (putnam_2007_b4_upper n → Bool) =>
        putnam_2007_b4_choicePair n sc.1 sc.2) := by
  classical
  let A := putnam_2007_b4_complexPoly P Q
  have hmul : A * A.map (starRingEnd ℂ) = putnam_2007_b4_polyC n := by
    dsimp [A]
    rw [putnam_2007_b4_complexPoly_mul_star P Q, hsol.1]
    simp [putnam_2007_b4_polyC, Polynomial.map_add, Polynomial.map_pow]
  have hAnat : A.natDegree = n :=
    putnam_2007_b4_natDegree_of_mul_star_eq_polyC hn hmul
  have hpoly_ne : putnam_2007_b4_polyC n ≠ 0 :=
    (putnam_2007_b4_polyC_monic n hn).ne_zero
  have hAne : A ≠ 0 := by
    intro hzero
    exact hpoly_ne (by simpa [hzero] using hmul.symm)
  have hAdeg : A.degree = (n : WithBot ℕ) :=
    (Polynomial.degree_eq_iff_natDegree_eq hAne).mpr hAnat
  have hAdeg_left : A.degree = P.degree := by
    dsimp [A]
    exact putnam_2007_b4_complexPoly_degree_eq_left hsol.2
  have hPdeg : P.degree = (n : WithBot ℕ) := by
    rw [← hAdeg_left, hAdeg]
  have hQdeg : Q.degree < (n : WithBot ℕ) := by
    rw [← hPdeg]
    exact hsol.2
  have hAleadc :
      A.leadingCoeff = (P.leadingCoeff : ℂ) := by
    dsimp [A]
    exact putnam_2007_b4_complexPoly_leadingCoeff_eq_left hAnat hPdeg hQdeg
  have hlcprod := congrArg (fun R : Polynomial ℂ => R.leadingCoeff) hmul
  change (A * A.map (starRingEnd ℂ)).leadingCoeff =
    (putnam_2007_b4_polyC n).leadingCoeff at hlcprod
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_map (starRingEnd ℂ),
    hAleadc, (putnam_2007_b4_polyC_monic n hn).leadingCoeff] at hlcprod
  have hsqC : ((P.leadingCoeff ^ 2 : ℝ) : ℂ) = 1 := by
    simpa [Complex.conj_ofReal, pow_two] using hlcprod
  have hsqR : P.leadingCoeff ^ 2 = (1 : ℝ) :=
    Complex.ofReal_injective hsqC
  have hpm : P.leadingCoeff = 1 ∨ P.leadingCoeff = -1 :=
    (sq_eq_one_iff).mp hsqR
  let sgn : Bool := decide (P.leadingCoeff = 1)
  let choice : putnam_2007_b4_upper n → Bool :=
    fun z => decide (A.eval (z : ℂ) = 0)
  have hlcsgn : A.leadingCoeff = if sgn then (1 : ℂ) else -1 := by
    rcases hpm with hpos | hneg
    · have hsgn : sgn = true := by simp [sgn, hpos]
      simp [hAleadc, hpos, hsgn]
    · have hsgn : sgn = false := by
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [sgn, hneg, hne]
      simp [hAleadc, hneg, hsgn]
  have hroots : ∀ z : putnam_2007_b4_upper n,
      A.IsRoot (putnam_2007_b4_selectedRoot z (choice z)) := by
    intro z
    dsimp [choice]
    exact putnam_2007_b4_selectedRoot_isRoot_of_mul_star hn hmul z
  have hAchoice : A = putnam_2007_b4_choicePoly n sgn choice :=
    putnam_2007_b4_eq_choicePoly_of_roots n hn sgn choice hAnat hlcsgn hroots
  refine ⟨(sgn, choice), ?_⟩
  apply Prod.ext
  · change putnam_2007_b4_rePoly (putnam_2007_b4_choicePoly n sgn choice) = P
    rw [← hAchoice]
    dsimp [A]
    exact putnam_2007_b4_rePoly_complexPoly P Q
  · change putnam_2007_b4_imPoly (putnam_2007_b4_choicePoly n sgn choice) = Q
    rw [← hAchoice]
    dsimp [A]
    exact putnam_2007_b4_imPoly_complexPoly P Q
/--
Let $n$ be a positive integer. Find the number of pairs $P, Q$ of polynomials with real coefficients such that
\[
(P(X))^2 + (Q(X))^2 = X^{2n} + 1
\]
and $\deg P > \deg Q$.
-/
theorem putnam_2007_b4
(n : ℕ) (npos : n > 0) :
({(P, Q) : (Polynomial ℝ) × (Polynomial ℝ) | P ^ 2 + Q ^ 2 = Polynomial.X ^ (2 * n) + 1 ∧ P.degree > Q.degree}.ncard = putnam_2007_b4_solution n) :=
by
  classical
  let S : Set ((Polynomial ℝ) × (Polynomial ℝ)) :=
    {(P, Q) : (Polynomial ℝ) × (Polynomial ℝ) |
      P ^ 2 + Q ^ 2 = Polynomial.X ^ (2 * n) + 1 ∧ P.degree > Q.degree}
  let build : Bool × (putnam_2007_b4_upper n → Bool) →
      (Polynomial ℝ) × (Polynomial ℝ) :=
    fun sc => putnam_2007_b4_choicePair n sc.1 sc.2
  have hS : S = Set.range build := by
    ext pq
    constructor
    · intro hpq
      rcases pq with ⟨P, Q⟩
      exact putnam_2007_b4_mem_range_choicePair n npos hpq
    · intro hpq
      rcases hpq with ⟨sc, rfl⟩
      exact putnam_2007_b4_choicePair_mem n npos sc.1 sc.2
  change S.ncard = putnam_2007_b4_solution n
  rw [hS, Set.ncard_range_of_injective
    (putnam_2007_b4_choicePair_injective n npos)]
  rw [putnam_2007_b4_solution, Nat.card_eq_fintype_card]
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    putnam_2007_b4_upper_card n npos]
  rw [Fintype.card_bool, pow_succ, Nat.mul_comm]
