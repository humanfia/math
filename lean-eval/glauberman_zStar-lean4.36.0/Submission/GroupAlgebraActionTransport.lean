import Submission.BrauerRamifiedBlockIdempotent

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance {α : Type*} : DecidableEq α := Classical.decEq α

universe u v

theorem irreducible_groupAlgebraAction_eq_zero_or_one
    {K : Type u} {G : Type v} {V : Type u}
    [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (e : MonoidAlgebra K G) (heidem : IsIdempotentElem e)
    (hecentral : ∀ z, e * z = z * e) :
    representationGroupAlgebraActionOf ρ e = 0 ∨
      representationGroupAlgebraActionOf ρ e = 1 := by
  have heCenter : e ∈ Submonoid.center (MonoidAlgebra K G) := by
    rw [Submonoid.mem_center_iff]
    exact fun z ↦ (hecentral z).symm
  let f := Representation.IntertwiningMap.centralAlgebraMul ρ heCenter
  rcases Representation.IsIrreducible.bijective_or_eq_zero f with hbij | hzero
  · right
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := hbij.2 x
    change representationGroupAlgebraActionOf ρ e x = x
    change representationGroupAlgebraActionOf ρ e y = x at hy
    have haction :
        representationGroupAlgebraActionOf ρ e *
            representationGroupAlgebraActionOf ρ e =
          representationGroupAlgebraActionOf ρ e := by
      rw [← map_mul, heidem.eq]
    calc
      representationGroupAlgebraActionOf ρ e x =
          representationGroupAlgebraActionOf ρ e
            (representationGroupAlgebraActionOf ρ e y) := by rw [hy]
      _ = (representationGroupAlgebraActionOf ρ e *
          representationGroupAlgebraActionOf ρ e) y := rfl
      _ = representationGroupAlgebraActionOf ρ e y := by rw [haction]
      _ = x := hy
  · left
    exact congrArg
      (fun h : Representation.IntertwiningMap ρ ρ ↦
        (h : Module.End K V)) hzero

private theorem representationGroupAlgebraActionOf_smul
    {K : Type u} {G : Type v} {V : Type u}
    [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (r : K) (a : MonoidAlgebra K G) :
    representationGroupAlgebraActionOf ρ (r • a) =
      r • representationGroupAlgebraActionOf ρ a := by
  exact map_smul (representationGroupAlgebraActionOf ρ) r a

private theorem monoidAlgebra_mapRingHom_smul'
    {R S : Type u} {G : Type v} [CommRing R] [CommRing S] [Monoid G]
    (f : R →+* S) (r : R) (a : MonoidAlgebra R G) :
    MonoidAlgebra.mapRingHom G f (r • a) =
      f r • MonoidAlgebra.mapRingHom G f a := by
  ext g
  simp [Algebra.smul_def]

theorem representationGroupAlgebraActionOf_toMatrix_map
    {R S : Type u} {G : Type v} {V W ι : Type u}
    [CommRing R] [CommRing S] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    [Fintype ι]
    (f : R →+* S) (ρ : Representation R G V)
    (σ : Representation S G W) (basisV : Module.Basis ι R V)
    (basisW : Module.Basis ι S W)
    (hmatrix : ∀ g,
      (LinearMap.toMatrix basisV basisV (ρ g)).map f =
        LinearMap.toMatrix basisW basisW (σ g))
    (a : MonoidAlgebra R G) :
    (LinearMap.toMatrix basisV basisV
      (representationGroupAlgebraActionOf ρ a)).map f =
    LinearMap.toMatrix basisW basisW
      (representationGroupAlgebraActionOf σ
        (MonoidAlgebra.mapRingHom G f a)) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      simpa only [MonoidAlgebra.of_apply,
        MonoidAlgebra.mapRingHom_single, map_one,
        representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul] using hmatrix g
  | add left right hleft hright =>
      rw [map_add, map_add, map_add, map_add, map_add]
      rw [Matrix.map_add _ (map_add f), hleft, hright]
  | smul r element helement =>
      rw [monoidAlgebra_mapRingHom_smul']
      rw [representationGroupAlgebraActionOf_smul,
        representationGroupAlgebraActionOf_smul]
      rw [map_smul, map_smul]
      rw [Matrix.map_smulₛₗ f f r (fun x ↦ map_mul f r x), helement]

theorem representationGroupAlgebraActionOf_eq_zero_or_one_of_toMatrix_map
    {R S : Type u} {G : Type v} {V W ι : Type u}
    [CommRing R] [CommRing S] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    [Fintype ι]
    (f : R →+* S) (hf : Function.Injective f)
    (ρ : Representation R G V) (σ : Representation S G W)
    (basisV : Module.Basis ι R V) (basisW : Module.Basis ι S W)
    (hmatrix : ∀ g,
      (LinearMap.toMatrix basisV basisV (ρ g)).map f =
        LinearMap.toMatrix basisW basisW (σ g))
    (a : MonoidAlgebra R G)
    (haction :
      representationGroupAlgebraActionOf σ
          (MonoidAlgebra.mapRingHom G f a) = 0 ∨
        representationGroupAlgebraActionOf σ
          (MonoidAlgebra.mapRingHom G f a) = 1) :
    representationGroupAlgebraActionOf ρ a = 0 ∨
      representationGroupAlgebraActionOf ρ a = 1 := by
  have htransport := representationGroupAlgebraActionOf_toMatrix_map
    f ρ σ basisV basisW hmatrix a
  rcases haction with hzero | hone
  · left
    apply (LinearMap.toMatrix basisV basisV).injective
    apply Matrix.map_injective hf
    change (LinearMap.toMatrix basisV basisV
        (representationGroupAlgebraActionOf ρ a)).map f =
      (LinearMap.toMatrix basisV basisV 0).map f
    rw [htransport, hzero]
    simp
  · right
    apply (LinearMap.toMatrix basisV basisV).injective
    apply Matrix.map_injective hf
    change (LinearMap.toMatrix basisV basisV
        (representationGroupAlgebraActionOf ρ a)).map f =
      (LinearMap.toMatrix basisV basisV 1).map f
    rw [htransport, hone]
    simp

theorem stableLatticeGroupAlgebraAction_coe
    {R K V : Type u} {G : Type v} [CommRing R] [Field K]
    [Algebra R K] [Group G] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G) (x : L.carrier) :
    ((stableLatticeGroupAlgebraAction ρ L a x : L.carrier) : V) =
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
        (MonoidAlgebra.mapRingHom G (algebraMap R K) a) (x : V) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single,
        map_one,
        representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul]
      rw [← MonoidAlgebra.of_apply]
      rw [stableLatticeGroupAlgebraAction_of_apply]
      rfl
  | add left right hleft hright =>
      rw [map_add, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply]
      exact congrArg₂ (· + ·) hleft hright
  | smul r element helement =>
      rw [monoidAlgebra_mapRingHom_smul']
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      rw [Submodule.coe_smul, helement,
        IsScalarTower.algebraMap_smul K]

theorem stableLatticeGroupAlgebraAction_eq_zero_or_one_of_ambient
    {R K V : Type u} {G : Type v} [CommRing R] [Field K]
    [Algebra R K] [Group G] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G)
    (haction :
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
          (MonoidAlgebra.mapRingHom G (algebraMap R K) a) = 0 ∨
        representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
          (MonoidAlgebra.mapRingHom G (algebraMap R K) a) = 1) :
    stableLatticeGroupAlgebraAction ρ L a = 0 ∨
      stableLatticeGroupAlgebraAction ρ L a = 1 := by
  rcases haction with hzero | hone
  · left
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [stableLatticeGroupAlgebraAction_coe]
    exact LinearMap.congr_fun hzero (x : V)
  · right
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [stableLatticeGroupAlgebraAction_coe]
    exact LinearMap.congr_fun hone (x : V)

end

end Submission
