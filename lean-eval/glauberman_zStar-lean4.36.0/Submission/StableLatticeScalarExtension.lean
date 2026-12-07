import Submission.StableLatticeCharpoly
import Mathlib.RingTheory.Localization.BaseChange

namespace Submission

noncomputable section

open scoped nonZeroDivisors

universe u v

noncomputable local instance stableLatticeSubtype_isLocalizedModule
    {R K V : Type u} {G : Type v} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ) :
    IsLocalizedModule (nonZeroDivisors R) L.carrier.subtype := by
  let ambientMap : V →ₗ[R] V := LinearMap.id
  letI : IsLocalizedModule (nonZeroDivisors R) ambientMap :=
    isLocalizedModule_id (nonZeroDivisors R) V K
  let localizedCarrier := L.carrier.localized' K
    (nonZeroDivisors R) ambientMap
  have hlocalized : localizedCarrier = ⊤ := by
    dsimp only [localizedCarrier]
    rw [Submodule.localized'_eq_span]
    simpa [ambientMap] using L.span_eq_top
  let toAmbient : localizedCarrier ≃ₗ[K] V :=
    LinearEquiv.ofTop localizedCarrier hlocalized
  let localizedMap : L.carrier →ₗ[R] V :=
    (toAmbient.restrictScalars R).toLinearMap.comp
      (L.carrier.toLocalized' K (nonZeroDivisors R) ambientMap)
  letI : IsLocalizedModule (nonZeroDivisors R) localizedMap :=
    IsLocalizedModule.of_linearEquiv (nonZeroDivisors R)
      (L.carrier.toLocalized' K (nonZeroDivisors R) ambientMap)
      (toAmbient.restrictScalars R)
  have hmap : localizedMap = L.carrier.subtype := by
    ext x
    change toAmbient ⟨x, ?_⟩ = x
    · rfl
    · rw [hlocalized]
      exact Submodule.mem_top
  exact hmap ▸ inferInstance

noncomputable def stableLatticeScalarExtensionEquiv
    {R K V : Type u} {G : Type v} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ) :
    TensorProduct R K L.carrier ≃ₗ[K] V :=
  LinearEquiv.extendScalarsOfIsLocalization (nonZeroDivisors R) K
    (IsLocalizedModule.linearEquiv (nonZeroDivisors R)
      (TensorProduct.mk R K L.carrier 1) L.carrier.subtype)

@[simp]
theorem stableLatticeScalarExtensionEquiv_tmul
    {R K V : Type u} {G : Type v} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : K) (x : L.carrier) :
    stableLatticeScalarExtensionEquiv ρ L (a ⊗ₜ[R] x) = a • (x : V) := by
  have htmul : a ⊗ₜ[R] x = a • (1 ⊗ₜ[R] x) := by
    rw [TensorProduct.smul_tmul']
    simp
  rw [htmul, map_smul]
  change a • stableLatticeScalarExtensionEquiv ρ L
    (TensorProduct.mk R K L.carrier 1 x) = _
  rw [stableLatticeScalarExtensionEquiv]
  congr 1
  exact IsLocalizedModule.linearEquiv_apply _ _ _ x

theorem stableLatticeScalarExtensionEquiv_intertwines
    {R K V : Type u} {G : Type v} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) (x : TensorProduct R K L.carrier) :
    stableLatticeScalarExtensionEquiv ρ L
        (stableLatticeReductionRepresentation (k := K) ρ L g x) =
      ρ g (stableLatticeScalarExtensionEquiv ρ L x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a x => simp

theorem stableLatticeFieldCharpoly_eq_ambient
    {R K V : Type u} {G : Type v} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V] [Module.Finite K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) :
    stableLatticeFieldCharpoly (k := K) ρ L g =
      LinearMap.charpoly (ρ g).toLinearMap := by
  letI : Module.Finite R L.carrier := Module.Finite.iff_fg.mpr L.fg
  letI : Module.Free R L.carrier := L.free
  let basis := Module.Free.chooseBasis R L.carrier
  letI : Finite (Module.Free.ChooseBasisIndex R L.carrier) :=
    Module.Finite.finite_basis basis
  letI : Module.Finite K (TensorProduct R K L.carrier) :=
    Module.Finite.of_basis (basis.baseChange K)
  have hconj : (stableLatticeScalarExtensionEquiv ρ L).conj
      (stableLatticeReductionEndRepresentation (k := K) ρ L g) =
        (ρ g).toLinearMap := by
    ext x
    change stableLatticeScalarExtensionEquiv ρ L
        (stableLatticeReductionRepresentation (k := K) ρ L g
          ((stableLatticeScalarExtensionEquiv ρ L).symm x)) =
      ρ g x
    rw [stableLatticeScalarExtensionEquiv_intertwines]
    simp
  change LinearMap.charpoly
      (stableLatticeReductionEndRepresentation (k := K) ρ L g) =
    LinearMap.charpoly (ρ g).toLinearMap
  rw [← hconj, LinearEquiv.charpoly_conj]

end

end Submission
