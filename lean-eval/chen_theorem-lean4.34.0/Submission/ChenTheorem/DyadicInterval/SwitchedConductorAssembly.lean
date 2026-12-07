import Submission.ChenTheorem.DyadicInterval.SwitchedHighConductorAssembly

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

open Chen.BombieriVinogradov

/-!
# Primitive-conductor assembly for the switched sequence

Character orthogonality initially leaves characters at the ambient sieve
modulus.  The exact primitive-lift formula turns each such twist into the
restricted primitive twist associated with the complementary factor.  This
file performs that finite reindexing and records a rectangular majorant in
which the conductor and complementary-factor weights are separated.
-/

/-- Character majorant before passage to primitive conductors. -/
noncomputable def unorderedAllCharacterMean (x Q : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 Q, (Nat.totient d : ℝ)⁻¹ *
    ∑ χ : DirichletCharacter ℂ d,
      if χ = 1 then 0 else ‖unorderedFactorTwist x χ‖

/-- Nonprincipal primitive twists at exact conductor `h`, with one fixed
complementary coprimality factor `k`. -/
noncomputable def unorderedRestrictedConductorNormSum
    (x k h : ℕ) : ℝ :=
  ∑ ψ : {χ : DirichletCharacter ℂ h // χ.IsPrimitive},
    if ψ.1 = 1 then 0 else ‖unorderedRestrictedFactorTwist x k ψ.1‖

theorem unorderedRestrictedConductorNormSum_nonneg (x k h : ℕ) :
    0 ≤ unorderedRestrictedConductorNormSum x k h := by
  unfold unorderedRestrictedConductorNormSum
  exact Finset.sum_nonneg fun ψ _ => by split_ifs <;> positivity

/-- Exact primitive-source form, retaining the complementary factor of each
ambient modulus. -/
noncomputable def unorderedPrimitiveSourceMean (x Q : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 Q, (Nat.totient d : ℝ)⁻¹ *
    ∑ h : ↥d.divisors,
      unorderedRestrictedConductorNormSum x (d / h.1) h.1

/-- Passage from ambient characters to primitive sources is exact for the
restricted switched twist. -/
theorem unorderedAllCharacterMean_eq_primitiveSourceMean (x Q : ℕ) :
    unorderedAllCharacterMean x Q = unorderedPrimitiveSourceMean x Q := by
  unfold unorderedAllCharacterMean unorderedPrimitiveSourceMean
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  let _ : NeZero d := ⟨hdpos.ne'⟩
  congr 1
  rw [sum_characters_real_eq_sum_primitiveLifts]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h hh
  unfold unorderedRestrictedConductorNormSum
  apply Finset.sum_congr rfl
  intro ψ hψ
  rw [unorderedFactorTwist_primitiveLift_eq_restricted]
  by_cases hone : ψ.1 = 1
  · rw [ite_eq_left hone,
      ite_eq_left ((primitiveLift_eq_one_iff d ⟨h, ψ⟩).2 hone)]
  · rw [ite_eq_right hone,
      ite_eq_right ((primitiveLift_eq_one_iff d ⟨h, ψ⟩).not.mpr hone)]

/-- The character-orthogonality majorant for any collection of positive odd
ambient moduli. -/
theorem sum_abs_unorderedFactorRemainder_le_allCharacterMean
    (x Q : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q)
    (hodd : ∀ d ∈ S, Odd d) :
    (∑ d ∈ S, |unorderedFactorRemainder x d|) ≤
      unorderedAllCharacterMean x Q := by
  unfold unorderedAllCharacterMean
  have hterm (d : ℕ) (hd : d ∈ S) :
      |unorderedFactorRemainder x d| ≤
        (Nat.totient d : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ d,
            if χ = 1 then 0 else ‖unorderedFactorTwist x χ‖ :=
    abs_unorderedFactorRemainder_le_character_mean
      (Finset.mem_Icc.mp (hS hd)).1 (hodd d hd)
  calc
    (∑ d ∈ S, |unorderedFactorRemainder x d|) ≤
        ∑ d ∈ S, (Nat.totient d : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ d,
            if χ = 1 then 0 else ‖unorderedFactorTwist x χ‖ := by
      exact Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ Icc 1 Q, (Nat.totient d : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ d,
            if χ = 1 then 0 else ‖unorderedFactorTwist x χ‖ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hS
        (fun d _hdT _hdS => by
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun χ _ => by
              by_cases hone : χ = 1 <;> simp [hone]))

/-- Reindex a divisor-supported ambient sum by its complementary factor. -/
theorem sum_divisor_terms_eq_sum_multiples
    (Q h : ℕ) (hh : 0 < h) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ Icc 1 Q,
        if h ∈ d.divisors then F (d / h) d else 0) =
      ∑ k ∈ Icc 1 (Q / h), F k (h * k) := by
  calc
    (∑ d ∈ Icc 1 Q,
        if h ∈ d.divisors then F (d / h) d else 0) =
        ∑ d ∈ (Icc 1 Q).filter (h ∣ ·), F (d / h) d := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := by
        have := (Finset.mem_Icc.mp hd).1
        omega
      simp [Nat.mem_divisors, hd0]
    _ = ∑ k ∈ Icc 1 (Q / h), F k (h * k) := by
      refine Finset.sum_bij (fun d _ => d / h) ?_ ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdIcc, hhd⟩
        rcases hhd with ⟨k, rfl⟩
        simp only [Finset.mem_Icc] at hdIcc ⊢
        have hkpos : 0 < k := by
          by_contra hk
          simp only [not_lt, nonpos_iff_eq_zero] at hk
          simp [hk] at hdIcc
        rw [Nat.mul_div_cancel_left _ hh]
        exact ⟨hkpos, (Nat.le_div_iff_mul_le hh).2 (by
          simpa [mul_comm] using hdIcc.2)⟩
      · intro d hd d' hd' heq
        rcases (Finset.mem_filter.mp hd).2 with ⟨k, hk⟩
        rcases (Finset.mem_filter.mp hd').2 with ⟨k', hk'⟩
        subst d
        subst d'
        simpa [Nat.mul_div_cancel_left _ hh] using congrArg (h * ·) heq
      · intro k hk
        have hkIcc := Finset.mem_Icc.mp hk
        refine ⟨h * k, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          constructor
          · apply Finset.mem_Icc.mpr
            constructor
            · exact Nat.one_le_iff_ne_zero.mpr
                (mul_ne_zero hh.ne' (by omega))
            · simpa [mul_comm] using
                (Nat.le_div_iff_mul_le hh).1 hkIcc.2
          · exact dvd_mul_right h k
        · simp [Nat.mul_div_cancel_left _ hh]
      · intro d hd
        rcases (Finset.mem_filter.mp hd).2 with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left _ hh]

theorem inv_totient_mul_le_mul_inv_totient
    {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    (Nat.totient (h * k) : ℝ)⁻¹ ≤
      (Nat.totient h : ℝ)⁻¹ * (Nat.totient k : ℝ)⁻¹ := by
  have hφh : (0 : ℝ) < Nat.totient h := by
    exact_mod_cast Nat.totient_pos.mpr hh
  have hφk : (0 : ℝ) < Nat.totient k := by
    exact_mod_cast Nat.totient_pos.mpr hk
  have hφhk : (0 : ℝ) < Nat.totient (h * k) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hh hk)
  have hsuper :
      (Nat.totient h : ℝ) * Nat.totient k ≤ Nat.totient (h * k) := by
    exact_mod_cast Nat.totient_super_multiplicative h k
  calc
    (Nat.totient (h * k) : ℝ)⁻¹ ≤
        ((Nat.totient h : ℝ) * Nat.totient k)⁻¹ :=
      (inv_le_inv₀ hφhk (mul_pos hφh hφk)).2 hsuper
    _ = (Nat.totient h : ℝ)⁻¹ * (Nat.totient k : ℝ)⁻¹ := by
      rw [mul_inv]

/-- Rectangular separated majorant for all ambient primitive sources. -/
theorem unorderedPrimitiveSourceMean_le_rectangular (x Q : ℕ) :
    unorderedPrimitiveSourceMean x Q ≤
      ∑ k ∈ Icc 1 Q, (Nat.totient k : ℝ)⁻¹ *
        ∑ h ∈ Icc 1 Q, (Nat.totient h : ℝ)⁻¹ *
          unorderedRestrictedConductorNormSum x k h := by
  rw [unorderedPrimitiveSourceMean]
  have hexpand (d : ℕ) (hd : d ∈ Icc 1 Q) :
      (Nat.totient d : ℝ)⁻¹ *
          (∑ h : ↥d.divisors,
            unorderedRestrictedConductorNormSum x (d / h.1) h.1) =
        ∑ h ∈ Icc 1 Q,
          if h ∈ d.divisors then
            (Nat.totient d : ℝ)⁻¹ *
              unorderedRestrictedConductorNormSum x (d / h) h
          else 0 := by
    rw [Finset.mul_sum]
    have hsubset : d.divisors ⊆ Icc 1 Q := by
      intro h hhmem
      have hdpos := (Finset.mem_Icc.mp hd).1
      have hhd := Nat.dvd_of_mem_divisors hhmem
      exact Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hhd hdpos,
          (Nat.le_of_dvd hdpos hhd).trans (Finset.mem_Icc.mp hd).2⟩
    rw [← Finset.sum_filter]
    rw [show (Icc 1 Q).filter (fun h => h ∈ d.divisors) = d.divisors by
      ext h
      simp only [Finset.mem_filter]
      constructor
      · exact fun hmem => hmem.2
      · exact fun hmem => ⟨hsubset hmem, hmem⟩]
    symm
    exact Finset.sum_subtype d.divisors (by simp)
      (fun h => (Nat.totient d : ℝ)⁻¹ *
        unorderedRestrictedConductorNormSum x (d / h) h)
  calc
    (∑ d ∈ Icc 1 Q, (Nat.totient d : ℝ)⁻¹ *
        ∑ h : ↥d.divisors,
          unorderedRestrictedConductorNormSum x (d / h.1) h.1) =
        ∑ d ∈ Icc 1 Q, ∑ h ∈ Icc 1 Q,
          if h ∈ d.divisors then
            (Nat.totient d : ℝ)⁻¹ *
              unorderedRestrictedConductorNormSum x (d / h) h
          else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      exact hexpand d hd
    _ = ∑ h ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q,
          if h ∈ d.divisors then
            (Nat.totient d : ℝ)⁻¹ *
              unorderedRestrictedConductorNormSum x (d / h) h
          else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ h ∈ Icc 1 Q, ∑ k ∈ Icc 1 (Q / h),
          (Nat.totient (h * k) : ℝ)⁻¹ *
            unorderedRestrictedConductorNormSum x k h := by
      apply Finset.sum_congr rfl
      intro h hhmem
      exact sum_divisor_terms_eq_sum_multiples Q h
        (Finset.mem_Icc.mp hhmem).1
        (fun k d => (Nat.totient d : ℝ)⁻¹ *
          unorderedRestrictedConductorNormSum x k h)
    _ ≤ ∑ h ∈ Icc 1 Q, ∑ k ∈ Icc 1 Q,
          ((Nat.totient h : ℝ)⁻¹ * (Nat.totient k : ℝ)⁻¹) *
            unorderedRestrictedConductorNormSum x k h := by
      apply Finset.sum_le_sum
      intro h hhmem
      have hhpos := (Finset.mem_Icc.mp hhmem).1
      have hsubset : Icc 1 (Q / h) ⊆ Icc 1 Q := by
        intro k hkmem
        have hkdata := Finset.mem_Icc.mp hkmem
        exact Finset.mem_Icc.mpr
          ⟨hkdata.1, hkdata.2.trans (Nat.div_le_self Q h)⟩
      calc
        (∑ k ∈ Icc 1 (Q / h), (Nat.totient (h * k) : ℝ)⁻¹ *
            unorderedRestrictedConductorNormSum x k h) ≤
            ∑ k ∈ Icc 1 (Q / h),
              ((Nat.totient h : ℝ)⁻¹ * (Nat.totient k : ℝ)⁻¹) *
                unorderedRestrictedConductorNormSum x k h := by
          apply Finset.sum_le_sum
          intro k hkmem
          exact mul_le_mul_of_nonneg_right
            (inv_totient_mul_le_mul_inv_totient hhpos
              (Finset.mem_Icc.mp hkmem).1)
            (unorderedRestrictedConductorNormSum_nonneg x k h)
        _ ≤ ∑ k ∈ Icc 1 Q,
              ((Nat.totient h : ℝ)⁻¹ * (Nat.totient k : ℝ)⁻¹) *
                unorderedRestrictedConductorNormSum x k h := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun k _hkQ _hkSmall =>
              mul_nonneg
                (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                  (inv_nonneg.mpr (Nat.cast_nonneg _)))
                (unorderedRestrictedConductorNormSum_nonneg x k h))
    _ = ∑ k ∈ Icc 1 Q, (Nat.totient k : ℝ)⁻¹ *
        ∑ h ∈ Icc 1 Q, (Nat.totient h : ℝ)⁻¹ *
          unorderedRestrictedConductorNormSum x k h := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring

/-- Primitive-source mean on a conductor interval for one complementary
factor. -/
noncomputable def unorderedRestrictedConductorMean
    (x k D Q : ℕ) : ℝ :=
  ∑ h ∈ Ioc D Q, (Nat.totient h : ℝ)⁻¹ *
    unorderedRestrictedConductorNormSum x k h

theorem unorderedRestrictedConductorMean_nonneg (x k D Q : ℕ) :
    0 ≤ unorderedRestrictedConductorMean x k D Q := by
  unfold unorderedRestrictedConductorMean
  exact Finset.sum_nonneg fun h _ =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (unorderedRestrictedConductorNormSum_nonneg x k h)

theorem unorderedRestrictedConductorNormSum_le_indicator
    (x k h : ℕ) :
    unorderedRestrictedConductorNormSum x k h ≤
      ∑ χ : DirichletCharacter ℂ h,
        if χ.IsPrimitive then
          ‖unorderedRestrictedFactorTwist x k χ‖ else 0 := by
  unfold unorderedRestrictedConductorNormSum
  calc
    (∑ ψ : {χ : DirichletCharacter ℂ h // χ.IsPrimitive},
        if ψ.1 = 1 then 0
        else ‖unorderedRestrictedFactorTwist x k ψ.1‖) ≤
        ∑ ψ : {χ : DirichletCharacter ℂ h // χ.IsPrimitive},
          ‖unorderedRestrictedFactorTwist x k ψ.1‖ := by
      apply Finset.sum_le_sum
      intro ψ hψ
      by_cases hone : ψ.1 = 1 <;> simp [hone]
    _ = ∑ χ ∈ (Finset.univ.filter
          (fun χ : DirichletCharacter ℂ h => χ.IsPrimitive)),
          ‖unorderedRestrictedFactorTwist x k χ‖ := by
      symm
      exact Finset.sum_subtype _ (by simp)
        (fun χ => ‖unorderedRestrictedFactorTwist x k χ‖)
    _ = ∑ χ : DirichletCharacter ℂ h,
        if χ.IsPrimitive then
          ‖unorderedRestrictedFactorTwist x k χ‖ else 0 := by
      rw [Finset.sum_filter]

theorem unorderedRestrictedConductorMean_le_primitiveMean
    (x k D Q : ℕ) :
    unorderedRestrictedConductorMean x k D Q ≤
      unorderedRestrictedPrimitiveMean x k D Q := by
  rw [unorderedRestrictedConductorMean]
  unfold unorderedRestrictedPrimitiveMean
  rw [sum_characterIndicesIoc_primitiveDyadicWeight_eq]
  apply Finset.sum_le_sum
  intro h hh
  exact mul_le_mul_of_nonneg_left
    (unorderedRestrictedConductorNormSum_le_indicator x k h)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The exact conductor mean is covered by disjoint doubling blocks, after
which the larger primitive mean can be used on each block. -/
theorem unorderedRestrictedConductorMean_le_sum_dyadic
    (x k P Q : ℕ) (hP : 1 ≤ P) :
    unorderedRestrictedConductorMean x k P Q ≤
      ∑ i ∈ conductorDyadicIndices P Q,
        unorderedRestrictedPrimitiveMean x k
          (2 ^ i * P) (2 ^ (i + 1) * P) := by
  let F : ℕ → ℝ := fun h =>
    (Nat.totient h : ℝ)⁻¹ *
      unorderedRestrictedConductorNormSum x k h
  let S : Finset ℕ :=
    (conductorDyadicIndices P Q).biUnion (typeIIDyadicBlock P)
  have hsubset : Ioc P Q ⊆ S := by
    simpa only [S] using (Ioc_subset_conductorDyadicBlocks (Q := Q) hP)
  have hF (h : ℕ) : 0 ≤ F h := by
    dsimp only [F]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (unorderedRestrictedConductorNormSum_nonneg x k h)
  calc
    unorderedRestrictedConductorMean x k P Q =
        ∑ h ∈ Ioc P Q, F h := by rfl
    _ ≤ ∑ h ∈ S, F h :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun h _hS _hmem => hF h)
    _ = ∑ i ∈ conductorDyadicIndices P Q,
          ∑ h ∈ typeIIDyadicBlock P i, F h :=
      Finset.sum_biUnion (conductorDyadicBlocks_pairwiseDisjoint P Q)
    _ = ∑ i ∈ conductorDyadicIndices P Q,
          unorderedRestrictedConductorMean x k
            (2 ^ i * P) (2 ^ (i + 1) * P) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [unorderedRestrictedConductorMean]
      simp only [typeIIDyadicBlock]
      rfl
    _ ≤ ∑ i ∈ conductorDyadicIndices P Q,
          unorderedRestrictedPrimitiveMean x k
            (2 ^ i * P) (2 ^ (i + 1) * P) := by
      exact Finset.sum_le_sum fun i _ =>
        unorderedRestrictedConductorMean_le_primitiveMean x k
          (2 ^ i * P) (2 ^ (i + 1) * P)

theorem sieveLevel_cast_le_rpow (x : ℕ) :
    (sieveLevel x : ℝ) ≤
      (x : ℝ) ^ ((4999 : ℝ) / 10000) := by
  unfold sieveLevel LinearSieve.powerSieveCutoff
  exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)

theorem sieveLevel_le_nat (x : ℕ) (hx : 1 ≤ x) : sieveLevel x ≤ x := by
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpow : (x : ℝ) ^ ((4999 : ℝ) / 10000) ≤ x :=
    Real.rpow_le_self_of_one_le hxR (by norm_num)
  exact_mod_cast (sieveLevel_cast_le_rpow x).trans hpow

/-- Summing all high primitive conductors costs one further logarithm for
the number of doubling blocks. -/
theorem eventually_unorderedRestrictedConductorMean_high (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ k : ℕ,
      unorderedRestrictedConductorMean x k
          (bvPolylogCutoff (A + 8) x) (sieveLevel x) ≤
        3 * (x : ℝ) / Real.log (x : ℝ) ^ (A + 3) := by
  have hblocks := eventually_unorderedRestrictedPrimitiveMean_high (A + 4)
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hblocks, hlog, eventually_ge_atTop 2] with
      x hblocks hlog hx
  intro k
  let P : ℕ := bvPolylogCutoff (A + 8) x
  have hxone : 1 ≤ x := by omega
  have hP : 1 ≤ P := by
    dsimp only [P]
    exact bvPolylogCutoff_pos (A + 8) x
  have hcount :
      ((conductorDyadicIndices P (sieveLevel x)).card : ℝ) ≤
        3 * Real.log (x : ℝ) :=
    conductor_block_count_cast_le_three_mul_log P (sieveLevel x) x
      (sieveLevel_le_nat x hxone) hxone hlog
  have hlogpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  calc
    unorderedRestrictedConductorMean x k
        (bvPolylogCutoff (A + 8) x) (sieveLevel x) ≤
        ∑ i ∈ conductorDyadicIndices P (sieveLevel x),
          unorderedRestrictedPrimitiveMean x k
            (2 ^ i * P) (2 ^ (i + 1) * P) := by
      simpa only [P] using
        unorderedRestrictedConductorMean_le_sum_dyadic
          x k P (sieveLevel x) hP
    _ ≤ ∑ _i ∈ conductorDyadicIndices P (sieveLevel x),
          (x : ℝ) / Real.log (x : ℝ) ^ (A + 4) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiLower : 2 ^ i * P < sieveLevel x :=
        mem_conductorDyadicIndices_lower_lt hi
      have hcut : Real.log (x : ℝ) ^ (A + 8) ≤ (P : ℝ) := by
        dsimp only [P]
        exact log_pow_le_bvPolylogCutoff_cast (A + 8) hxone
      have hlower :
          Real.log (x : ℝ) ^ ((A + 4) + 4) ≤
            ((2 ^ i * P : ℕ) : ℝ) := by
        have hnat : P ≤ 2 ^ i * P := by
          exact Nat.le_mul_of_pos_left P (pow_pos (by omega) i)
        exact hcut.trans (by exact_mod_cast hnat)
      have hupper : ((2 ^ i * P : ℕ) : ℝ) ≤
          (x : ℝ) ^ ((4999 : ℝ) / 10000) := by
        have hiLowerR : ((2 ^ i * P : ℕ) : ℝ) ≤ sieveLevel x := by
          exact_mod_cast hiLower.le
        exact hiLowerR.trans (sieveLevel_cast_le_rpow x)
      have hblock := hblocks k (2 ^ i * P) hlower hupper
      rw [show 2 ^ (i + 1) * P = 2 * (2 ^ i * P) by
        rw [pow_succ]
        ring]
      exact hblock
    _ = ((conductorDyadicIndices P (sieveLevel x)).card : ℝ) *
          ((x : ℝ) / Real.log (x : ℝ) ^ (A + 4)) := by simp
    _ ≤ (3 * Real.log (x : ℝ)) *
          ((x : ℝ) / Real.log (x : ℝ) ^ (A + 4)) := by
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 3 * (x : ℝ) / Real.log (x : ℝ) ^ (A + 3) := by
      simp only [pow_add]
      field_simp [hlogpos.ne']

end Chen.DyadicInterval
