import Mathlib

/-!
# Seed vocabulary for `oai_377_infinity_harmonic_c1alpha`

Named versions of the Mathlib-only formulas that the frozen types of this tree spell out
(`NOTES.md` §4). Use these definitions in proofs and in glue, to shorten goals and to state
helper lemmas. **Do not use them in frozen types**: a child's statement must use Mathlib and
`ChallengeDeps` only, and spell the formula out. Each definition has an `_iff` lemma, proved by
`Iff.rfl`, whose right-hand side is word for word the spelling in the frozen types, so
`(isDirSubsolution_iff ..).1 h` or `.2` moves between the two forms.

* `IsDirSubsolution ξ U g`: `g` is a viscosity subsolution of `D²φ[ξ(Dφ), ξ(Dφ)] ≥ 0` on `U`
  (the hypothesis shape of the children SR and ST).
* `spaceTimeDir L`: the direction `(∇ₓφ, 1)` of the limiting equation, from `L = Dφ(z)`.
* `IsSpaceTimeSolution v`: `v` is a viscosity solution of `D²v[(∇ₓv, 1)] = 0` on `ℝᵐ × ℝ`
  (the hypothesis shape of the child LV).
* `HasFit v C0 x t R`: a fit (3.2) of `v` at `(x, t)` of radius `R` and error `C0 * R`.
* `Penv ℓ f`, `Menv ℓ f`: the quadratic envelopes (4.7) `P_ℓ f`, `M_ℓ f`.
-/

set_option autoImplicit false

namespace Submission.Seed.IHarm

/-- `g` is a viscosity subsolution of `D²φ[ξ(Dφ), ξ(Dφ)] ≥ 0` on `U`: every `C²` upper test `φ`
at `z ∈ U` (`φ z = g z`, `g ≤ φ` near `z`) satisfies the inequality at `z`. -/
def IsDirSubsolution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : (V →L[ℝ] ℝ) → V) (U : Set V) (g : V → ℝ) : Prop :=
  ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g z →
    (∀ᶠ y in nhds z, g y ≤ φ y) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ (fderiv ℝ φ z)) (ξ (fderiv ℝ φ z))

theorem isDirSubsolution_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : (V →L[ℝ] ℝ) → V) (U : Set V) (g : V → ℝ) :
    IsDirSubsolution ξ U g ↔
      ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g z →
        (∀ᶠ y in nhds z, g y ≤ φ y) →
          0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ (fderiv ℝ φ z)) (ξ (fderiv ℝ φ z)) :=
  Iff.rfl

/-- The space-time direction `(∇ₓφ(z), 1)` of `D²v[(∇ₓv, 1)] = 0`, from `L = Dφ(z)`. -/
noncomputable def spaceTimeDir {m : ℕ} (L : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin m) × ℝ :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
    (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ))

/-- `v` is a viscosity solution of `D²v[(∇ₓv, 1)] = 0` on `ℝᵐ × ℝ` (tests in all variables). -/
def IsSpaceTimeSolution {m : ℕ} (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) : Prop :=
  ∀ (z : EuclideanSpace ℝ (Fin m) × ℝ) (φ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ),
    ContDiffAt ℝ 2 φ z → φ z = v z →
      ((∀ᶠ w in nhds z, v w ≤ φ w) →
        0 ≤ fderiv ℝ (fderiv ℝ φ) z (spaceTimeDir (fderiv ℝ φ z))
          (spaceTimeDir (fderiv ℝ φ z))) ∧
      ((∀ᶠ w in nhds z, φ w ≤ v w) →
        fderiv ℝ (fderiv ℝ φ) z (spaceTimeDir (fderiv ℝ φ z))
          (spaceTimeDir (fderiv ℝ φ z)) ≤ 0)

theorem isSpaceTimeSolution_iff {m : ℕ} (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) :
    IsSpaceTimeSolution v ↔
      ∀ (z : EuclideanSpace ℝ (Fin m) × ℝ) (φ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ),
        ContDiffAt ℝ 2 φ z → φ z = v z →
        ((∀ᶠ w in nhds z, v w ≤ φ w) →
          0 ≤ fderiv ℝ (fderiv ℝ φ) z
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
              ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ))
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
              ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ))) ∧
        ((∀ᶠ w in nhds z, φ w ≤ v w) →
          fderiv ℝ (fderiv ℝ φ) z
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
              ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ))
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
              ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ≤ 0) :=
  Iff.rfl

/-- A fit (3.2) of `v` at `(x, t)` of radius `R` and error `C0 * R`: some `(p, a)` such that
`|v(x+h, t+ℓ) - v(x,t) - ⟪p,h⟫ - (a - ‖p‖²/2) ℓ| ≤ C0 R` on the sheared box `|ℓ| ≤ R`,
`‖h - ℓ p‖ ≤ R`. -/
def HasFit {m : ℕ} (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) (C0 : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (t R : ℝ) : Prop :=
  ∃ (p : EuclideanSpace ℝ (Fin m)) (a : ℝ), ∀ (h : EuclideanSpace ℝ (Fin m)) (ℓ : ℝ),
    |ℓ| ≤ R → ‖h - ℓ • p‖ ≤ R →
      |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * R

theorem hasFit_iff {m : ℕ} (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) (C0 : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (t R : ℝ) :
    HasFit v C0 x t R ↔
      ∃ (p : EuclideanSpace ℝ (Fin m)) (a : ℝ), ∀ (h : EuclideanSpace ℝ (Fin m)) (ℓ : ℝ),
        |ℓ| ≤ R → ‖h - ℓ • p‖ ≤ R →
          |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * R :=
  Iff.rfl

/-- The forward envelope (4.7): `P_ℓ f (x, t) = sup_y (f (y, t + ℓ) - ‖y - x‖² / (2ℓ))`
(`sSup` of a range: meaningful under the growth bounds, where the supremum is attained). -/
noncomputable def Penv {m : ℕ} (ℓ : ℝ) (f : EuclideanSpace ℝ (Fin m) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ :=
  sSup (Set.range fun y : EuclideanSpace ℝ (Fin m) => f (y, z.2 + ℓ) - ‖y - z.1‖ ^ 2 / (2 * ℓ))

/-- The backward envelope (4.7): `M_ℓ f (x, t) = inf_y (f (y, t - ℓ) + ‖y - x‖² / (2ℓ))`. -/
noncomputable def Menv {m : ℕ} (ℓ : ℝ) (f : EuclideanSpace ℝ (Fin m) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ :=
  sInf (Set.range fun y : EuclideanSpace ℝ (Fin m) => f (y, z.2 - ℓ) + ‖y - z.1‖ ^ 2 / (2 * ℓ))

end Submission.Seed.IHarm
