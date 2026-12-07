import Submission.OrderTwoPointGroup
import Submission.ModularPointGroup

open LeanEval.Geometry.WallpaperGroupsProblem

namespace Submission.Catalogue

noncomputable section

open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups Modular

private theorem choose_orientation_of_canonical_pair
    (G : CrystallographicGroup 2)
    (r : normalizedIntegralOrientationPointGroup G)
    (hr : ∀ x : normalizedIntegralOrientationPointGroup G,
      x ∈ Subgroup.zpowers r)
    (γ C : SL(2, ℤ))
    (hpair :
      γ * normalizedIntegralOrientationToSL G r * γ⁻¹ ∈
        ({C, C⁻¹} : Finset SL(2, ℤ))) :
    ∃ r' : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r') ∧
      γ * normalizedIntegralOrientationToSL G r' * γ⁻¹ = C := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
  rcases hpair with hpair | hpair
  · exact ⟨r, hr, hpair⟩
  · refine ⟨r⁻¹, ?_, ?_⟩
    · intro x
      rw [Subgroup.zpowers_inv]
      exact hr x
    · rw [map_inv]
      calc
        γ * (normalizedIntegralOrientationToSL G r)⁻¹ * γ⁻¹ =
            (γ * normalizedIntegralOrientationToSL G r * γ⁻¹)⁻¹ := by
              group
        _ = (C⁻¹)⁻¹ := by rw [hpair]
        _ = C := inv_inv C

/-- The trivial orientation subgroup has the identity as a generator. -/
theorem normalizedIntegralOrientation_generator_orderOne
    (G : CrystallographicGroup 2)
    (hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 1) :
    ∃ r : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r) ∧
      (↑(normalizedIntegralPointGroupHom G r.1) :
          Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  obtain ⟨a, ha⟩ :=
    Nat.card_eq_one_iff_exists.mp hcard
  have hunique (x : normalizedIntegralOrientationPointGroup G) : x = 1 :=
    (ha x).trans (ha 1).symm
  refine ⟨1, ?_, ?_⟩
  · intro x
    rw [hunique x]
    exact Subgroup.one_mem _
  · simp

/--
An order-three orientation subgroup has a generator whose matrix is exactly
the canonical order-three rotation after an integral basis change.
-/
theorem normalizedIntegralOrientation_generator_orderThree_normalForm
    (G : CrystallographicGroup 2)
    (hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 3) :
    ∃ r : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r) ∧
      ∃ γ : SL(2, ℤ),
        (γ : Matrix (Fin 2) (Fin 2) ℤ) *
              (↑(normalizedIntegralPointGroupHom G r.1) :
                Matrix (Fin 2) (Fin 2) ℤ) *
              (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
            integralRotationThreeMatrix := by
  obtain ⟨r, hr, γ, hcases⟩ :=
    normalizedIntegralOrientation_generator_exact_canonical_normalForm
      G (Or.inl hcard)
  rcases hcases with hthree | hfour | hsix
  · obtain ⟨r', hr', hconj⟩ :=
      choose_orientation_of_canonical_pair G r hr γ
        (ModularGroup.T⁻¹ * ModularGroup.S) hthree.2
    refine ⟨r', hr', γ, ?_⟩
    have hmatrix := congrArg Subtype.val hconj
    calc
      _ = (↑(ModularGroup.T⁻¹ * ModularGroup.S : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) := by
          simpa [coe_normalizedIntegralOrientationToSL] using hmatrix
      _ = integralRotationThreeMatrix := by decide
  · omega
  · omega

/--
An order-four orientation subgroup has a generator whose matrix is exactly
the canonical quarter-turn after an integral basis change.
-/
theorem normalizedIntegralOrientation_generator_orderFour_normalForm
    (G : CrystallographicGroup 2)
    (hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 4) :
    ∃ r : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r) ∧
      ∃ γ : SL(2, ℤ),
        (γ : Matrix (Fin 2) (Fin 2) ℤ) *
              (↑(normalizedIntegralPointGroupHom G r.1) :
                Matrix (Fin 2) (Fin 2) ℤ) *
              (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
            integralRotationFourMatrix := by
  obtain ⟨r, hr, γ, hcases⟩ :=
    normalizedIntegralOrientation_generator_exact_canonical_normalForm
      G (Or.inr (Or.inl hcard))
  rcases hcases with hthree | hfour | hsix
  · omega
  · obtain ⟨r', hr', hconj⟩ :=
      choose_orientation_of_canonical_pair G r hr γ
        ModularGroup.S hfour.2
    refine ⟨r', hr', γ, ?_⟩
    have hmatrix := congrArg Subtype.val hconj
    calc
      _ = (↑(ModularGroup.S : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) := by
          simpa [coe_normalizedIntegralOrientationToSL] using hmatrix
      _ = integralRotationFourMatrix := by decide
  · omega

/--
An order-six orientation subgroup has a generator whose matrix is exactly
the canonical sixth-turn after an integral basis change.
-/
theorem normalizedIntegralOrientation_generator_orderSix_normalForm
    (G : CrystallographicGroup 2)
    (hcard :
      Nat.card (normalizedIntegralOrientationPointGroup G) = 6) :
    ∃ r : normalizedIntegralOrientationPointGroup G,
      (∀ x : normalizedIntegralOrientationPointGroup G,
        x ∈ Subgroup.zpowers r) ∧
      ∃ γ : SL(2, ℤ),
        (γ : Matrix (Fin 2) (Fin 2) ℤ) *
              (↑(normalizedIntegralPointGroupHom G r.1) :
                Matrix (Fin 2) (Fin 2) ℤ) *
              (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) =
            integralRotationSixMatrix := by
  obtain ⟨r, hr, γ, hcases⟩ :=
    normalizedIntegralOrientation_generator_exact_canonical_normalForm
      G (Or.inr (Or.inr hcard))
  rcases hcases with hthree | hfour | hsix
  · omega
  · omega
  · obtain ⟨r', hr', hconj⟩ :=
      choose_orientation_of_canonical_pair G r hr γ
        (ModularGroup.S * ModularGroup.T) hsix.2
    refine ⟨r', hr', γ, ?_⟩
    have hmatrix := congrArg Subtype.val hconj
    calc
      _ = (↑(ModularGroup.S * ModularGroup.T : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) := by
          simpa [coe_normalizedIntegralOrientationToSL] using hmatrix
      _ = integralRotationSixMatrix := by decide

end

end Submission.Catalogue
