import Mathlib

namespace Submission

structure StableLattice
    (R K G V : Type*) [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) where
  carrier : Submodule R V
  fg : carrier.FG
  free : Module.Free R carrier
  stable : ∀ (g : G) (x : carrier), ρ g x ∈ carrier
  span_eq_top : Submodule.span K (carrier : Set V) = ⊤

private noncomputable def stableLatticeGenerator
    {R K G V ι : Type*} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (basis : Module.Basis ι K V) :
    G × ι → V :=
  fun index ↦ ρ index.1 (basis index.2)

noncomputable def orbitLattice
    {R K G V ι : Type*} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (basis : Module.Basis ι K V) :
    Submodule R V :=
  Submodule.span R
    (Set.range (stableLatticeGenerator (R := R) ρ basis))

private theorem orbitLattice_fg
    {R K G V ι : Type*} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    [Finite G] [Finite ι]
    (ρ : G →* (V ≃ₗ[K] V)) (basis : Module.Basis ι K V) :
    (orbitLattice (R := R) ρ basis : Submodule R V).FG := by
  apply Submodule.fg_span
  exact Set.toFinite _

private theorem orbitLattice_stable
    {R K G V ι : Type*} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (basis : Module.Basis ι K V)
    (g : G) {x : V} (hx : x ∈ orbitLattice (R := R) ρ basis) :
    ρ g x ∈ orbitLattice (R := R) ρ basis := by
  let action : V →ₗ[R] V := (ρ g).toLinearMap.restrictScalars R
  change action x ∈ orbitLattice (R := R) ρ basis
  refine Submodule.span_induction (p := fun y _ ↦
    action y ∈ orbitLattice (R := R) ρ basis) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨index, rfl⟩
    apply Submodule.subset_span
    refine ⟨(g * index.1, index.2), ?_⟩
    dsimp only [stableLatticeGenerator, action]
    exact congrArg (fun f : V ≃ₗ[K] V ↦ f (basis index.2))
      (map_mul ρ g index.1)
  · rw [map_zero]
    exact (orbitLattice (R := R) ρ basis).zero_mem
  · intro y z _ _ hy hz
    simpa using (orbitLattice (R := R) ρ basis).add_mem hy hz
  · intro r y _ hy
    simpa using (orbitLattice (R := R) ρ basis).smul_mem r hy

private theorem orbitLattice_span_eq_top
    {R K G V ι : Type*} [CommRing R] [Field K] [Group G]
    [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (basis : Module.Basis ι K V) :
    Submodule.span K (orbitLattice (R := R) ρ basis : Set V) = ⊤ := by
  apply top_unique
  rw [← basis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨index, rfl⟩
  apply Submodule.subset_span
  refine ⟨(1, index), ?_⟩
  simp [stableLatticeGenerator]

noncomputable def stableLatticeOfBasis
    {R K G V ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V] [Finite ι]
    (ρ : G →* (V ≃ₗ[K] V)) (basis : Module.Basis ι K V) :
    StableLattice R K G V ρ := by
  let lattice : Submodule R V := orbitLattice (R := R) ρ basis
  have hfg : lattice.FG := orbitLattice_fg (R := R) ρ basis
  letI : Module.Finite R lattice := Module.Finite.iff_fg.mpr hfg
  letI : Module.IsTorsionFree R V :=
    Module.IsTorsionFree.trans_faithfulSMul R K V
  letI : Module.Free R lattice :=
    Module.free_of_finite_type_torsion_free'
  exact
    { carrier := lattice
      fg := hfg
      free := inferInstance
      stable := fun g x ↦ orbitLattice_stable (R := R) ρ basis g x.property
      span_eq_top := orbitLattice_span_eq_top (R := R) ρ basis }

theorem exists_stableLattice
    {R K G V : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V] [Module.Finite K V]
    (ρ : G →* (V ≃ₗ[K] V)) :
    Nonempty (StableLattice R K G V ρ) := by
  let basis := Module.Free.chooseBasis K V
  letI : Finite (Module.Free.ChooseBasisIndex K V) :=
    Module.Finite.finite_basis basis
  exact ⟨stableLatticeOfBasis ρ basis⟩

end Submission
