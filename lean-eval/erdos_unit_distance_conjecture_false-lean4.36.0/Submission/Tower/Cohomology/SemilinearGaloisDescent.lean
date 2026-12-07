import Submission.Tower.Cohomology.QuadraticAntiInvariantSimpleRootCentrality

/-!
# A semilinear automorphism criterion for Galois descent

The automorphisms over an intermediate field account for half of the expected
automorphisms over a quadratic base.  An extra base-field automorphism outside
that half supplies the second coset, forcing the full extension to be Galois.
-/

namespace Submission.Tower.Cohomology

set_option linter.style.haveILetI false

/-- A Galois extension over `K` is already Galois over `F` when its
`K`-automorphisms provide one half of the expected automorphisms and one
additional `F`-automorphism moves an element fixed by that entire half. -/
theorem isGalois_of_extra_semilinear_automorphism
    (F K R : Type*) [Field F] [Field K] [Field R]
    [Algebra F K] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R]
    [FiniteDimensional F R] [FiniteDimensional K R]
    [IsGalois K R]
    (T : R ≃ₐ[F] R) (u : R)
    (hu : ∀ s : R ≃ₐ[K] R, s u = u)
    (hTu : T u ≠ u)
    (hdim : Module.finrank F R = 2 * Module.finrank K R) :
    IsGalois F R := by
  let i : Gal(R/K) →* Gal(R/F) := AlgEquiv.restrictScalarsHom F
  let extra : Sum Gal(R/K) Gal(R/K) → Gal(R/F)
    | Sum.inl s => i s
    | Sum.inr s => T * i s
  have hextra : Function.Injective extra := by
    intro x y hxy
    cases x with
    | inl s =>
        cases y with
        | inl t =>
            have hst : s = t :=
              AlgEquiv.restrictScalarsHom_injective F hxy
            exact congrArg Sum.inl hst
        | inr t =>
            exfalso
            have hv := DFunLike.congr_fun hxy u
            change s u = T (t u) at hv
            rw [hu s, hu t] at hv
            exact hTu hv.symm
    | inr s =>
        cases y with
        | inl t =>
            exfalso
            have hv := DFunLike.congr_fun hxy u
            change T (s u) = t u at hv
            rw [hu s, hu t] at hv
            exact hTu hv
        | inr t =>
            have hst : s = t :=
              AlgEquiv.restrictScalarsHom_injective F
                (mul_left_cancel hxy)
            exact congrArg Sum.inr hst
  have hlower := Nat.card_le_card_of_injective extra hextra
  have hlower' : Module.finrank F R ≤ Nat.card Gal(R/F) := by
    rw [hdim]
    simpa only [Nat.card_sum, IsGalois.card_aut_eq_finrank, two_mul] using hlower
  have hupper : Nat.card Gal(R/F) ≤ Module.finrank F R := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  exact IsGalois.of_card_aut_eq_finrank F R
    (Nat.le_antisymm hupper hlower')

/-- The two candidate cosets used in the semilinear counting argument. -/
def semilinearCosetMap
    (F K R : Type*) [Field F] [Field K] [Field R]
    [Algebra F K] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R]
    (T : R ≃ₐ[F] R) :
    Sum Gal(R/K) Gal(R/K) → Gal(R/F)
  | Sum.inl s => s.restrictScalars F
  | Sum.inr s => T * s.restrictScalars F

/-- Moving an element fixed by every `K`-automorphism makes the two-coset
map injective. -/
theorem semilinearCosetMap_injective
    (F K R : Type*) [Field F] [Field K] [Field R]
    [Algebra F K] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R]
    (T : R ≃ₐ[F] R) (u : R)
    (hu : ∀ s : R ≃ₐ[K] R, s u = u)
    (hTu : T u ≠ u) :
    Function.Injective (semilinearCosetMap F K R T) := by
  intro x y hxy
  cases x with
  | inl s =>
      cases y with
      | inl t =>
          have hst : s = t :=
            AlgEquiv.restrictScalars_injective F hxy
          exact congrArg Sum.inl hst
      | inr t =>
          exfalso
          have hv := DFunLike.congr_fun hxy u
          change s u = T (t u) at hv
          rw [hu s, hu t] at hv
          exact hTu hv.symm
  | inr s =>
      cases y with
      | inl t =>
          exfalso
          have hv := DFunLike.congr_fun hxy u
          change T (s u) = t u at hv
          rw [hu s, hu t] at hv
          exact hTu hv
      | inr t =>
          have hst : s = t :=
            AlgEquiv.restrictScalars_injective F (mul_left_cancel hxy)
          exact congrArg Sum.inr hst

/-- Under the exact quadratic dimension identity, the two injective cosets
exhaust all automorphisms over the smaller field. -/
theorem semilinearCosetMap_surjective
    (F K R : Type*) [Field F] [Field K] [Field R]
    [Algebra F K] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R]
    [FiniteDimensional F R] [FiniteDimensional K R]
    [IsGalois K R]
    (T : R ≃ₐ[F] R) (u : R)
    (hu : ∀ s : R ≃ₐ[K] R, s u = u)
    (hTu : T u ≠ u)
    (hdim : Module.finrank F R = 2 * Module.finrank K R) :
    Function.Surjective (semilinearCosetMap F K R T) := by
  letI : IsGalois F R :=
    isGalois_of_extra_semilinear_automorphism
      F K R T u hu hTu hdim
  refine ((Nat.bijective_iff_injective_and_card
    (semilinearCosetMap F K R T)).2 ?_).2
  refine ⟨semilinearCosetMap_injective F K R T u hu hTu, ?_⟩
  rw [Nat.card_sum, IsGalois.card_aut_eq_finrank K R,
    IsGalois.card_aut_eq_finrank F R, hdim, two_mul]

/-- If the extra semilinear automorphism commutes with the first coset, it
commutes with the whole automorphism group. -/
theorem extra_semilinear_automorphism_central
    (F K R : Type*) [Field F] [Field K] [Field R]
    [Algebra F K] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R]
    [FiniteDimensional F R] [FiniteDimensional K R]
    [IsGalois K R]
    (T : R ≃ₐ[F] R) (u : R)
    (hu : ∀ s : R ≃ₐ[K] R, s u = u)
    (hTu : T u ≠ u)
    (hdim : Module.finrank F R = 2 * Module.finrank K R)
    (hcentral : ∀ s : R ≃ₐ[K] R,
      Commute T (s.restrictScalars F)) :
    ∀ s : R ≃ₐ[F] R, Commute T s := by
  intro s
  obtain ⟨q, rfl⟩ :=
    semilinearCosetMap_surjective F K R T u hu hTu hdim s
  cases q with
  | inl g => exact hcentral g
  | inr g => exact (Commute.refl T).mul_right (hcentral g)

end Submission.Tower.Cohomology
