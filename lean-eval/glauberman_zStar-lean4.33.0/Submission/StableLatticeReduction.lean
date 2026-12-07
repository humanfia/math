import Submission.ResidueFieldBridge
import Submission.StableLattice
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace Submission

noncomputable section

universe u v

noncomputable def stableLatticeLinearEquiv
    {R K V : Type u} {G : Type v} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) : L.carrier ≃ₗ[R] L.carrier where
  toFun x := ⟨ρ g x, L.stable g x⟩
  invFun x := ⟨ρ g⁻¹ x, L.stable g⁻¹ x⟩
  left_inv x := by
    apply Subtype.ext
    change ρ g⁻¹ (ρ g x) = x
    rw [← LinearEquiv.mul_apply, ← map_mul]
    simp
  right_inv x := by
    apply Subtype.ext
    change ρ g (ρ g⁻¹ x) = x
    rw [← LinearEquiv.mul_apply, ← map_mul]
    simp
  map_add' x y := by
    apply Subtype.ext
    exact map_add (ρ g) x.1 y.1
  map_smul' r x := by
    apply Subtype.ext
    exact (ρ g).toLinearMap.map_smul_of_tower r x.1

@[simp]
theorem stableLatticeLinearEquiv_apply
    {R K V : Type u} {G : Type v} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) (x : L.carrier) :
    (stableLatticeLinearEquiv ρ L g x : V) = ρ g x :=
  rfl

noncomputable def stableLatticeRepresentation
    {R K V : Type u} {G : Type v} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ) :
    G →* (L.carrier ≃ₗ[R] L.carrier) where
  toFun := stableLatticeLinearEquiv ρ L
  map_one' := by
    ext x
    change ρ 1 x = x
    simp
  map_mul' := by
    intro g h
    ext x
    change ρ (g * h) x = ρ g (ρ h x)
    rw [map_mul]
    rfl

@[simp]
theorem stableLatticeRepresentation_apply
    {R K V : Type u} {G : Type v} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) (x : L.carrier) :
    (stableLatticeRepresentation ρ L g x : V) = ρ g x :=
  rfl

noncomputable def stableLatticeReductionRepresentation
    {R K k V : Type u} {G : Type v} [CommRing R] [Field K] [Field k]
    [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ) :
    G →* (TensorProduct R k L.carrier ≃ₗ[k]
      TensorProduct R k L.carrier) where
  toFun g := (stableLatticeRepresentation ρ L g).baseChange R k
  map_one' := by
    rw [map_one, LinearEquiv.baseChange_one]
  map_mul' := by
    intro g h
    rw [map_mul, LinearEquiv.baseChange_mul]

@[simp]
theorem stableLatticeReductionRepresentation_tmul
    {R K k V : Type u} {G : Type v} [CommRing R] [Field K] [Field k]
    [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) (a : k) (x : L.carrier) :
    stableLatticeReductionRepresentation (k := k) ρ L g (a ⊗ₜ[R] x) =
      a ⊗ₜ[R] stableLatticeRepresentation ρ L g x :=
  rfl

noncomputable def stableLatticeReductionEndRepresentation
    {R K k V : Type u} {G : Type v} [CommRing R] [Field K] [Field k]
    [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ) :
    Representation k G (TensorProduct R k L.carrier) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (stableLatticeReductionRepresentation (k := k) ρ L)

@[simp]
theorem stableLatticeReductionEndRepresentation_tmul
    {R K k V : Type u} {G : Type v} [CommRing R] [Field K] [Field k]
    [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (g : G) (a : k) (x : L.carrier) :
    stableLatticeReductionEndRepresentation (k := k) ρ L g (a ⊗ₜ[R] x) =
      a ⊗ₜ[R] stableLatticeRepresentation ρ L g x :=
  rfl

noncomputable def stableLatticeReductionFDRep
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k]
    [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ) :
    FDRep k G := by
  letI : Module.Finite R L.carrier := Module.Finite.iff_fg.mpr L.fg
  letI : Module.Free R L.carrier := L.free
  let basis := Module.Free.chooseBasis R L.carrier
  letI : Finite (Module.Free.ChooseBasisIndex R L.carrier) :=
    Module.Finite.finite_basis basis
  letI : Module.Finite k (TensorProduct R k L.carrier) :=
    Module.Finite.of_basis (basis.baseChange k)
  exact FDRep.of (stableLatticeReductionEndRepresentation (k := k) ρ L)

theorem stableLatticeReductionFDRep_rho
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k]
    [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ) :
    FDRep.ρ (stableLatticeReductionFDRep (k := k) ρ L) =
      stableLatticeReductionEndRepresentation (k := k) ρ L :=
  rfl

end

end Submission
