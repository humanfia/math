import Submission.IntegralPointGroup

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane ModularGroup
open scoped MatrixGroups Modular

/--
The finite list of matrices that can identify boundary points of the standard
modular fundamental domain.  It is the matrix portion of
`ModularGroup.cases_of_mem_fd_smul_mem_fd`.
-/
def modularStabilizerCandidates : Finset SL(2, ℤ) :=
  {1, -1, T, -T, T⁻¹, -T⁻¹, S, -S,
    T * S, -(T * S), T⁻¹ * S * T⁻¹, -(T⁻¹ * S * T⁻¹),
    S * T⁻¹, -(S * T⁻¹), S * T, -(S * T),
    T * S * T, -(T * S * T), T⁻¹ * S, -(T⁻¹ * S)}

/-- The finite-order portion of the modular boundary stabilizer list. -/
def finiteModularStabilizerCandidates : Finset SL(2, ℤ) :=
  {1, -1, S, -S,
    T * S, -(T * S), S * T⁻¹, -(S * T⁻¹),
    S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)}

/-- The finite modular candidates having a specified integral trace. -/
def finiteModularStabilizerCandidatesOfTrace (t : ℤ) :
    Finset SL(2, ℤ) :=
  finiteModularStabilizerCandidates.filter fun A =>
    (A : Matrix (Fin 2) (Fin 2) ℤ).trace = t

private theorem finiteModularStabilizerCandidatesOfTrace_neg_one :
    finiteModularStabilizerCandidatesOfTrace (-1) =
      {-(T * S), S * T⁻¹, -(S * T), T⁻¹ * S} := by
  decide

private theorem finiteModularStabilizerCandidatesOfTrace_zero :
    finiteModularStabilizerCandidatesOfTrace 0 = {S, -S} := by
  decide

private theorem finiteModularStabilizerCandidatesOfTrace_one :
    finiteModularStabilizerCandidatesOfTrace 1 =
      {T * S, -(S * T⁻¹), S * T, -(T⁻¹ * S)} := by
  decide

/--
The trace `-1` candidates are, after at most the adjacent-domain change
`T⁻¹`, the two generators of the canonical order-three subgroup.
-/
theorem finiteModularCandidate_trace_neg_one_normalForm
    (A : SL(2, ℤ)) (hA : A ∈ finiteModularStabilizerCandidates)
    (htrace : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -1) :
    ∃ δ : SL(2, ℤ),
      δ * A * δ⁻¹ ∈
        ({T⁻¹ * S, (T⁻¹ * S)⁻¹} : Finset SL(2, ℤ)) := by
  have hfiltered :
      A ∈ finiteModularStabilizerCandidatesOfTrace (-1) :=
    Finset.mem_filter.mpr ⟨hA, htrace⟩
  rw [finiteModularStabilizerCandidatesOfTrace_neg_one] at hfiltered
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfiltered
  rcases hfiltered with rfl | rfl | rfl | rfl
  · exact ⟨T⁻¹, by decide⟩
  · exact ⟨T⁻¹, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

/--
The trace-zero candidates are precisely the two generators of the canonical
order-four subgroup.
-/
theorem finiteModularCandidate_trace_zero_normalForm
    (A : SL(2, ℤ)) (hA : A ∈ finiteModularStabilizerCandidates)
    (htrace : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0) :
    ∃ δ : SL(2, ℤ),
      δ * A * δ⁻¹ ∈ ({S, S⁻¹} : Finset SL(2, ℤ)) := by
  have hfiltered :
      A ∈ finiteModularStabilizerCandidatesOfTrace 0 :=
    Finset.mem_filter.mpr ⟨hA, htrace⟩
  rw [finiteModularStabilizerCandidatesOfTrace_zero] at hfiltered
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfiltered
  rcases hfiltered with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

/--
The trace-one candidates are, after at most the adjacent-domain change
`T⁻¹`, the two generators of the canonical order-six subgroup.
-/
theorem finiteModularCandidate_trace_one_normalForm
    (A : SL(2, ℤ)) (hA : A ∈ finiteModularStabilizerCandidates)
    (htrace : (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 1) :
    ∃ δ : SL(2, ℤ),
      δ * A * δ⁻¹ ∈
        ({S * T, (S * T)⁻¹} : Finset SL(2, ℤ)) := by
  have hfiltered :
      A ∈ finiteModularStabilizerCandidatesOfTrace 1 :=
    Finset.mem_filter.mpr ⟨hA, htrace⟩
  rw [finiteModularStabilizerCandidatesOfTrace_one] at hfiltered
  simp only [Finset.mem_insert, Finset.mem_singleton] at hfiltered
  rcases hfiltered with rfl | rfl | rfl | rfl
  · exact ⟨T⁻¹, by decide⟩
  · exact ⟨T⁻¹, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

/-- Integral trace is invariant under conjugation in `SL(2, ℤ)`. -/
theorem specialLinear_trace_conj (γ A : SL(2, ℤ)) :
    (↑(γ * A * γ⁻¹) : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_cycle]
  rw [← Matrix.SpecialLinearGroup.coe_mul]
  have hcancel : γ⁻¹ * γ = 1 := by group
  rw [hcancel, Matrix.SpecialLinearGroup.coe_one, one_mul]

private theorem T_pow_twelve_ne_one :
    (T : SL(2, ℤ)) ^ 12 ≠ 1 := by
  decide

private theorem neg_T_pow_twelve_ne_one :
    (-T : SL(2, ℤ)) ^ 12 ≠ 1 := by
  decide

private theorem T_inv_pow_twelve_ne_one :
    (T⁻¹ : SL(2, ℤ)) ^ 12 ≠ 1 := by
  decide

private theorem neg_T_inv_pow_twelve_ne_one :
    (-T⁻¹ : SL(2, ℤ)) ^ 12 ≠ 1 := by
  decide

private theorem T_inv_S_T_inv_pow_twelve_ne_one :
    (T⁻¹ * S * T⁻¹ : SL(2, ℤ)) ^ 12 ≠ 1 := by
  decide

private theorem neg_T_inv_S_T_inv_pow_twelve_ne_one :
    (-(T⁻¹ * S * T⁻¹) : SL(2, ℤ)) ^ 12 ≠ 1 := by
  decide

private theorem T_S_T_pow_twelve_ne_one :
    (T * S * T : SL(2, ℤ)) ^ 12 ≠ 1 := by
  decide

private theorem neg_T_S_T_pow_twelve_ne_one :
    (-(T * S * T) : SL(2, ℤ)) ^ 12 ≠ 1 := by
  decide

/-- A determinant-one integral matrix with trace `-1`, `0`, or `1` is elliptic over `ℝ`. -/
theorem mapGL_isElliptic_of_trace_eq_neg_one_or_zero_or_one
    (A : SL(2, ℤ))
    (htrace :
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
        (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
          (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 1) :
    (SpecialLinearGroup.mapGL ℝ A).IsElliptic := by
  change
    ((↑(SpecialLinearGroup.mapGL ℝ A) :
      Matrix (Fin 2) (Fin 2) ℝ).discr) < 0
  rw [Matrix.discr_fin_two]
  have htraceReal :
      (↑(SpecialLinearGroup.mapGL ℝ A) :
          Matrix (Fin 2) (Fin 2) ℝ).trace =
        ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
    simp [Matrix.trace_fin_two]
  have hdetReal :
      (↑(SpecialLinearGroup.mapGL ℝ A) :
          Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    simpa using
      (SpecialLinearGroup.map (Int.castRingHom ℝ) A).property
  rw [htraceReal, hdetReal]
  rcases htrace with h | h | h <;> norm_num [h]

/--
An integral special-linear matrix fixing a point of the upper half-plane is
conjugate to one of the finitely many boundary stabilizers in the standard
modular fundamental domain.
-/
theorem exists_conj_mem_modularStabilizerCandidates_of_fixedPoint
    (A : SL(2, ℤ)) (z : ℍ) (hz : A • z = z) :
    ∃ γ : SL(2, ℤ),
      γ * A * γ⁻¹ ∈ modularStabilizerCandidates := by
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
  let B : SL(2, ℤ) := γ * A * γ⁻¹
  let w : ℍ := γ • z
  have hfix : B • w = w := by
    dsimp [B, w]
    calc
      (γ * A * γ⁻¹) • (γ • z) =
          (γ * A) • (γ⁻¹ • (γ • z)) :=
        mul_smul _ _ _
      _ = (γ * A) • z := by rw [inv_smul_smul]
      _ = γ • (A • z) := mul_smul _ _ _
      _ = γ • z := by rw [hz]
  have hBw : B • w ∈ 𝒟 := by
    rw [hfix]
    exact hγ
  have hcases :=
    ModularGroup.cases_of_mem_fd_smul_mem_fd
      (g := B) (z := w) hγ hBw
  refine ⟨γ, ?_⟩
  dsimp [B] at hcases ⊢
  simp only [modularStabilizerCandidates, Finset.mem_insert,
    Finset.mem_singleton]
  grind

/--
If the fixed-point matrix also has exponent dividing twelve, the parabolic
`±T` boundary identifications are impossible.
-/
theorem exists_conj_mem_finiteModularStabilizerCandidates
    (A : SL(2, ℤ)) (z : ℍ) (hz : A • z = z)
    (hpow : A ^ 12 = 1) :
    ∃ γ : SL(2, ℤ),
      γ * A * γ⁻¹ ∈ finiteModularStabilizerCandidates := by
  obtain ⟨γ, hγ⟩ :=
    exists_conj_mem_modularStabilizerCandidates_of_fixedPoint A z hz
  let B : SL(2, ℤ) := γ * A * γ⁻¹
  have hBpow : B ^ 12 = 1 := by
    dsimp [B]
    calc
      (γ * A * γ⁻¹) ^ 12 = γ * A ^ 12 * γ⁻¹ :=
        conj_pow
      _ = 1 := by rw [hpow]; group
  refine ⟨γ, ?_⟩
  dsimp [B] at hγ hBpow ⊢
  simp only [modularStabilizerCandidates, finiteModularStabilizerCandidates,
    Finset.mem_insert, Finset.mem_singleton] at hγ ⊢
  grind [T_pow_twelve_ne_one, neg_T_pow_twelve_ne_one,
    T_inv_pow_twelve_ne_one, neg_T_inv_pow_twelve_ne_one,
    T_inv_S_T_inv_pow_twelve_ne_one,
    neg_T_inv_S_T_inv_pow_twelve_ne_one,
    T_S_T_pow_twelve_ne_one, neg_T_S_T_pow_twelve_ne_one]

/--
An elliptic finite-order integral matrix is conjugate into the finite
stabilizer list, with its fixed point supplied canonically by the elliptic
matrix API.
-/
theorem exists_conj_mem_finiteModularStabilizerCandidates_of_trace
    (A : SL(2, ℤ))
    (htrace :
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
        (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
          (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 1)
    (hpow : A ^ 12 = 1) :
    ∃ γ : SL(2, ℤ),
      γ * A * γ⁻¹ ∈ finiteModularStabilizerCandidates := by
  let g : GL (Fin 2) ℝ := SpecialLinearGroup.mapGL ℝ A
  have hell : g.IsElliptic :=
    mapGL_isElliptic_of_trace_eq_neg_one_or_zero_or_one A htrace
  let z : ℍ := UpperHalfPlane.fixedPt g hell
  have hdet : g.val.det = 1 := by
    dsimp [g]
    simpa using
      (SpecialLinearGroup.map (Int.castRingHom ℝ) A).property
  have hpos : 0 < g.val.det := by
    rw [hdet]
    norm_num
  have hzGL : g • z = z :=
    (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mpr rfl
  have hz : A • z = z := by
    change g • z = z
    exact hzGL
  exact
    exists_conj_mem_finiteModularStabilizerCandidates
      A z hz hpow

/--
The three elliptic trace cases are conjugate to a generator or inverse
generator of the canonical order-three, order-four, or order-six subgroup.
-/
theorem exists_conj_mem_canonicalRotationPair_of_trace
    (A : SL(2, ℤ))
    (htrace :
      (A : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
        (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
          (A : Matrix (Fin 2) (Fin 2) ℤ).trace = 1)
    (hpow : A ^ 12 = 1) :
    ∃ γ : SL(2, ℤ),
      γ * A * γ⁻¹ ∈
          ({T⁻¹ * S, (T⁻¹ * S)⁻¹} : Finset SL(2, ℤ)) ∨
        γ * A * γ⁻¹ ∈ ({S, S⁻¹} : Finset SL(2, ℤ)) ∨
        γ * A * γ⁻¹ ∈
          ({S * T, (S * T)⁻¹} : Finset SL(2, ℤ)) := by
  obtain ⟨γ, hγ⟩ :=
    exists_conj_mem_finiteModularStabilizerCandidates_of_trace
      A htrace hpow
  let B : SL(2, ℤ) := γ * A * γ⁻¹
  have htraceB :
      (B : Matrix (Fin 2) (Fin 2) ℤ).trace =
        (A : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    exact specialLinear_trace_conj γ A
  rcases htrace with hneg | hzero | hone
  · obtain ⟨δ, hδ⟩ :=
      finiteModularCandidate_trace_neg_one_normalForm
        B hγ (htraceB.trans hneg)
    refine ⟨δ * γ, Or.inl ?_⟩
    have heq :
        (δ * γ) * A * (δ * γ)⁻¹ = δ * B * δ⁻¹ := by
      dsimp [B]
      group
    rw [heq]
    exact hδ
  · obtain ⟨δ, hδ⟩ :=
      finiteModularCandidate_trace_zero_normalForm
        B hγ (htraceB.trans hzero)
    refine ⟨δ * γ, Or.inr (Or.inl ?_)⟩
    have heq :
        (δ * γ) * A * (δ * γ)⁻¹ = δ * B * δ⁻¹ := by
      dsimp [B]
      group
    rw [heq]
    exact hδ
  · obtain ⟨δ, hδ⟩ :=
      finiteModularCandidate_trace_one_normalForm
        B hγ (htraceB.trans hone)
    refine ⟨δ * γ, Or.inr (Or.inr ?_)⟩
    have heq :
        (δ * γ) * A * (δ * γ)⁻¹ = δ * B * δ⁻¹ := by
      dsimp [B]
      group
    rw [heq]
    exact hδ

/--
The middle three trace cases of a normalized crystallographic rotation have
an explicit modular normal form.
-/
theorem normalizedIntegralOrientation_exists_modular_normalForm
    (G : LeanEval.Geometry.WallpaperGroupsProblem.CrystallographicGroup 2)
    (A : normalizedIntegralOrientationPointGroup G)
    (htrace :
      (↑(normalizedIntegralPointGroupHom G A.1) :
          Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
        (↑(normalizedIntegralPointGroupHom G A.1) :
          Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
        (↑(normalizedIntegralPointGroupHom G A.1) :
          Matrix (Fin 2) (Fin 2) ℤ).trace = 1) :
    ∃ γ : SL(2, ℤ),
      γ * normalizedIntegralOrientationToSL G A * γ⁻¹ ∈
        finiteModularStabilizerCandidates := by
  let a : SL(2, ℤ) := normalizedIntegralOrientationToSL G A
  have htraceA :
      (a : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
        (a : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
          (a : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 := by
    simpa [a, normalizedIntegralOrientationToSL] using htrace
  have hpowPoint : A.1 ^ 12 = 1 := by
    apply Subtype.ext
    exact normalizedPointGroup_pow_twelve G A.1
  have hpowKernel : A ^ 12 = 1 := by
    apply Subtype.ext
    exact hpowPoint
  have hpowa : a ^ 12 = 1 := by
    calc
      a ^ 12 =
          normalizedIntegralOrientationToSL G (A ^ 12) := by
        symm
        exact map_pow (normalizedIntegralOrientationToSL G) A 12
      _ = 1 := by rw [hpowKernel]; exact map_one _
  simpa [a] using
    exists_conj_mem_finiteModularStabilizerCandidates_of_trace
      a htraceA hpowa

/--
For rotation orders three, four, and six, choose a cyclic generator and put
its integral matrix into one of the explicit modular normal forms.
-/
theorem normalizedIntegralOrientation_generator_modular_normalForm
    (G : LeanEval.Geometry.WallpaperGroupsProblem.CrystallographicGroup 2)
    (hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 3 ∨
        Nat.card (normalizedIntegralOrientationPointGroup G) = 4 ∨
          Nat.card (normalizedIntegralOrientationPointGroup G) = 6) :
    ∃ r : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r) ∧
      ∃ γ : SL(2, ℤ),
        γ * normalizedIntegralOrientationToSL G r * γ⁻¹ ∈
          finiteModularStabilizerCandidates := by
  obtain ⟨r, hr, htrace⟩ :=
    normalizedIntegralOrientation_exists_generator_trace_middle G hcard
  obtain ⟨γ, hγ⟩ :=
    normalizedIntegralOrientation_exists_modular_normalForm G r htrace
  exact ⟨r, hr, γ, hγ⟩

/--
For rotation orders three, four, and six, a cyclic generator is integrally
conjugate to a generator or inverse generator of one canonical rotation
subgroup.
-/
theorem normalizedIntegralOrientation_generator_canonical_normalForm
    (G : LeanEval.Geometry.WallpaperGroupsProblem.CrystallographicGroup 2)
    (hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 3 ∨
        Nat.card (normalizedIntegralOrientationPointGroup G) = 4 ∨
          Nat.card (normalizedIntegralOrientationPointGroup G) = 6) :
    ∃ r : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r) ∧
      ∃ γ : SL(2, ℤ),
        γ * normalizedIntegralOrientationToSL G r * γ⁻¹ ∈
            ({T⁻¹ * S, (T⁻¹ * S)⁻¹} : Finset SL(2, ℤ)) ∨
          γ * normalizedIntegralOrientationToSL G r * γ⁻¹ ∈
            ({S, S⁻¹} : Finset SL(2, ℤ)) ∨
          γ * normalizedIntegralOrientationToSL G r * γ⁻¹ ∈
            ({S * T, (S * T)⁻¹} : Finset SL(2, ℤ)) := by
  obtain ⟨r, hr, htrace⟩ :=
    normalizedIntegralOrientation_exists_generator_trace_middle G hcard
  let a : SL(2, ℤ) := normalizedIntegralOrientationToSL G r
  have htraceA :
      (a : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
        (a : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
          (a : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 := by
    simpa [a, normalizedIntegralOrientationToSL] using htrace
  have hpowPoint : r.1 ^ 12 = 1 := by
    apply Subtype.ext
    exact normalizedPointGroup_pow_twelve G r.1
  have hpowKernel : r ^ 12 = 1 := by
    apply Subtype.ext
    exact hpowPoint
  have hpowa : a ^ 12 = 1 := by
    calc
      a ^ 12 =
          normalizedIntegralOrientationToSL G (r ^ 12) := by
        symm
        exact map_pow (normalizedIntegralOrientationToSL G) r 12
      _ = 1 := by rw [hpowKernel]; exact map_one _
  obtain ⟨γ, hγ⟩ :=
    exists_conj_mem_canonicalRotationPair_of_trace a htraceA hpowa
  exact ⟨r, hr, γ, by simpa [a] using hγ⟩

private theorem mem_orderThreePair_of_middlePair_and_pow_three
    (B : SL(2, ℤ))
    (hB :
      B ∈ ({T⁻¹ * S, (T⁻¹ * S)⁻¹} : Finset SL(2, ℤ)) ∨
        B ∈ ({S, S⁻¹} : Finset SL(2, ℤ)) ∨
        B ∈ ({S * T, (S * T)⁻¹} : Finset SL(2, ℤ)))
    (hpow : B ^ 3 = 1) :
    B ∈ ({T⁻¹ * S, (T⁻¹ * S)⁻¹} : Finset SL(2, ℤ)) := by
  rcases hB with hthree | hfour | hsix
  · exact hthree
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hfour
    exfalso
    rcases hfour with hB | hB
    · rw [hB] at hpow
      exact (by decide : (S : SL(2, ℤ)) ^ 3 ≠ 1) hpow
    · rw [hB] at hpow
      exact (by decide : (S⁻¹ : SL(2, ℤ)) ^ 3 ≠ 1) hpow
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hsix
    exfalso
    rcases hsix with hB | hB
    · rw [hB] at hpow
      exact (by decide : (S * T : SL(2, ℤ)) ^ 3 ≠ 1) hpow
    · rw [hB] at hpow
      exact
        (by decide : ((S * T)⁻¹ : SL(2, ℤ)) ^ 3 ≠ 1) hpow

private theorem mem_orderFourPair_of_middlePair_and_pow_four
    (B : SL(2, ℤ))
    (hB :
      B ∈ ({T⁻¹ * S, (T⁻¹ * S)⁻¹} : Finset SL(2, ℤ)) ∨
        B ∈ ({S, S⁻¹} : Finset SL(2, ℤ)) ∨
        B ∈ ({S * T, (S * T)⁻¹} : Finset SL(2, ℤ)))
    (hpow : B ^ 4 = 1) :
    B ∈ ({S, S⁻¹} : Finset SL(2, ℤ)) := by
  rcases hB with hthree | hfour | hsix
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hthree
    exfalso
    rcases hthree with hB | hB
    · rw [hB] at hpow
      exact
        (by decide : (T⁻¹ * S : SL(2, ℤ)) ^ 4 ≠ 1) hpow
    · rw [hB] at hpow
      exact
        (by decide : ((T⁻¹ * S)⁻¹ : SL(2, ℤ)) ^ 4 ≠ 1) hpow
  · exact hfour
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hsix
    exfalso
    rcases hsix with hB | hB
    · rw [hB] at hpow
      exact (by decide : (S * T : SL(2, ℤ)) ^ 4 ≠ 1) hpow
    · rw [hB] at hpow
      exact
        (by decide : ((S * T)⁻¹ : SL(2, ℤ)) ^ 4 ≠ 1) hpow

private theorem mem_orderSixPair_of_middlePair_and_exact_six
    (B : SL(2, ℤ))
    (hB :
      B ∈ ({T⁻¹ * S, (T⁻¹ * S)⁻¹} : Finset SL(2, ℤ)) ∨
        B ∈ ({S, S⁻¹} : Finset SL(2, ℤ)) ∨
        B ∈ ({S * T, (S * T)⁻¹} : Finset SL(2, ℤ)))
    (hpowSix : B ^ 6 = 1) (hpowThree : B ^ 3 ≠ 1) :
    B ∈ ({S * T, (S * T)⁻¹} : Finset SL(2, ℤ)) := by
  rcases hB with hthree | hfour | hsix
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hthree
    exfalso
    rcases hthree with hB | hB
    · apply hpowThree
      rw [hB]
      decide
    · apply hpowThree
      rw [hB]
      decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hfour
    exfalso
    rcases hfour with hB | hB
    · rw [hB] at hpowSix
      exact (by decide : (S : SL(2, ℤ)) ^ 6 ≠ 1) hpowSix
    · rw [hB] at hpowSix
      exact (by decide : (S⁻¹ : SL(2, ℤ)) ^ 6 ≠ 1) hpowSix
  · exact hsix

/--
The cardinality of the cyclic orientation subgroup selects the corresponding
canonical order-three, order-four, or order-six generator pair.
-/
theorem normalizedIntegralOrientation_generator_exact_canonical_normalForm
    (G : LeanEval.Geometry.WallpaperGroupsProblem.CrystallographicGroup 2)
    (hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 3 ∨
        Nat.card (normalizedIntegralOrientationPointGroup G) = 4 ∨
          Nat.card (normalizedIntegralOrientationPointGroup G) = 6) :
    ∃ r : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r) ∧
      ∃ γ : SL(2, ℤ),
        (Nat.card (normalizedIntegralOrientationPointGroup G) = 3 ∧
          γ * normalizedIntegralOrientationToSL G r * γ⁻¹ ∈
            ({T⁻¹ * S, (T⁻¹ * S)⁻¹} : Finset SL(2, ℤ))) ∨
        (Nat.card (normalizedIntegralOrientationPointGroup G) = 4 ∧
          γ * normalizedIntegralOrientationToSL G r * γ⁻¹ ∈
            ({S, S⁻¹} : Finset SL(2, ℤ))) ∨
        (Nat.card (normalizedIntegralOrientationPointGroup G) = 6 ∧
          γ * normalizedIntegralOrientationToSL G r * γ⁻¹ ∈
            ({S * T, (S * T)⁻¹} : Finset SL(2, ℤ))) := by
  obtain ⟨r, hr, γ, hγ⟩ :=
    normalizedIntegralOrientation_generator_canonical_normalForm G hcard
  letI : Finite (normalizedIntegralOrientationPointGroup G) :=
    normalizedIntegralOrientationPointGroup_finite G
  have horder :
      orderOf r =
        Nat.card (normalizedIntegralOrientationPointGroup G) :=
    orderOf_eq_card_of_forall_mem_zpowers hr
  let a : SL(2, ℤ) := normalizedIntegralOrientationToSL G r
  let B : SL(2, ℤ) := γ * a * γ⁻¹
  have hmapPow (n : ℕ) (hrpow : r ^ n = 1) : a ^ n = 1 := by
    calc
      a ^ n = normalizedIntegralOrientationToSL G (r ^ n) := by
        symm
        exact map_pow (normalizedIntegralOrientationToSL G) r n
      _ = 1 := by rw [hrpow]; exact map_one _
  have hconjPow (n : ℕ) (hapow : a ^ n = 1) : B ^ n = 1 := by
    dsimp [B]
    calc
      (γ * a * γ⁻¹) ^ n = γ * a ^ n * γ⁻¹ :=
        conj_pow
      _ = 1 := by rw [hapow]; group
  rcases hcard with hc3 | hc4 | hc6
  · have hrpow : r ^ 3 = 1 := by
      rw [← hc3, ← horder]
      exact pow_orderOf_eq_one r
    have hBpow : B ^ 3 = 1 :=
      hconjPow 3 (hmapPow 3 hrpow)
    have hBthree :=
      mem_orderThreePair_of_middlePair_and_pow_three
        B (by simpa [B, a] using hγ) hBpow
    exact ⟨r, hr, γ, Or.inl ⟨hc3, by simpa [B, a] using hBthree⟩⟩
  · have hrpow : r ^ 4 = 1 := by
      rw [← hc4, ← horder]
      exact pow_orderOf_eq_one r
    have hBpow : B ^ 4 = 1 :=
      hconjPow 4 (hmapPow 4 hrpow)
    have hBfour :=
      mem_orderFourPair_of_middlePair_and_pow_four
        B (by simpa [B, a] using hγ) hBpow
    exact
      ⟨r, hr, γ, Or.inr (Or.inl
        ⟨hc4, by simpa [B, a] using hBfour⟩)⟩
  · have hrpowSix : r ^ 6 = 1 := by
      rw [← hc6, ← horder]
      exact pow_orderOf_eq_one r
    have hrpowThree : r ^ 3 ≠ 1 := by
      intro hr3
      have hdvd : orderOf r ∣ 3 :=
        orderOf_dvd_iff_pow_eq_one.mpr hr3
      rw [horder, hc6] at hdvd
      norm_num at hdvd
    have hapowThree : a ^ 3 ≠ 1 := by
      intro ha3
      apply hrpowThree
      apply normalizedIntegralOrientationToSL_injective G
      calc
        normalizedIntegralOrientationToSL G (r ^ 3) = a ^ 3 :=
          map_pow (normalizedIntegralOrientationToSL G) r 3
        _ = 1 := ha3
        _ = normalizedIntegralOrientationToSL G 1 :=
          (map_one _).symm
    have hBpowThree : B ^ 3 ≠ 1 := by
      intro hB3
      apply hapowThree
      calc
        a ^ 3 = γ⁻¹ * B ^ 3 * γ := by
          dsimp [B]
          rw [conj_pow]
          group
        _ = 1 := by rw [hB3]; group
    have hBpowSix : B ^ 6 = 1 :=
      hconjPow 6 (hmapPow 6 hrpowSix)
    have hBsix :=
      mem_orderSixPair_of_middlePair_and_exact_six
        B (by simpa [B, a] using hγ) hBpowSix hBpowThree
    exact
      ⟨r, hr, γ, Or.inr (Or.inr
        ⟨hc6, by simpa [B, a] using hBsix⟩)⟩

end

end Submission.Catalogue
