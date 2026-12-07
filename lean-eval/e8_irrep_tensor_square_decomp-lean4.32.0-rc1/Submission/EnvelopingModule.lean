import ChallengeDeps

open LeanEval.RepresentationTheory

namespace Submission.EnvelopingModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The natural Lie generators generate the universal enveloping algebra. -/
theorem adjoin_range_iota :
    Algebra.adjoin R (Set.range (UniversalEnvelopingAlgebra.ι R :
      L → UniversalEnvelopingAlgebra R L)) = ⊤ := by
  let A := Algebra.adjoin R (Set.range (UniversalEnvelopingAlgebra.ι R :
    L → UniversalEnvelopingAlgebra R L))
  let j : L →ₗ⁅R⁆ A :=
    { toFun := fun x ↦ ⟨UniversalEnvelopingAlgebra.ι R x,
        Algebra.subset_adjoin ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext ((UniversalEnvelopingAlgebra.ι R).map_add x y)
      map_smul' := fun r x ↦ Subtype.ext ((UniversalEnvelopingAlgebra.ι R).map_smul r x)
      map_lie' := by
        intro x y
        apply Subtype.ext
        change UniversalEnvelopingAlgebra.ι R ⁅x, y⁆ =
          ⁅UniversalEnvelopingAlgebra.ι R x, UniversalEnvelopingAlgebra.ι R y⁆
        exact (UniversalEnvelopingAlgebra.ι R).map_lie x y }
  let g := UniversalEnvelopingAlgebra.lift R j
  have hg : A.val.comp g = AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    simp [g, j, A]
  apply top_unique
  intro u _
  change u ∈ A
  have hu := DFunLike.congr_fun hg u
  change ((g u : A) : UniversalEnvelopingAlgebra R L) = u at hu
  rw [← hu]
  exact (g u).property

private noncomputable def commutingSubalgebra (f : M →ₗ⁅R,L⁆ N) :
    Subalgebra R (UniversalEnvelopingAlgebra R L) where
  carrier := {u | ∀ m, f
    ((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M) u) m) =
      (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L N) u) (f m)}
  mul_mem' := by
    intro a b ha hb m
    simp only [map_mul, Module.End.mul_apply]
    rw [ha, hb]
  add_mem' := by
    intro a b ha hb m
    simp only [map_add, LinearMap.add_apply]
    rw [ha, hb]
  algebraMap_mem' := by
    intro r m
    simp

private theorem commutingSubalgebra_eq_top (f : M →ₗ⁅R,L⁆ N) :
    commutingSubalgebra f = ⊤ := by
  apply top_unique
  rw [← adjoin_range_iota (R := R) (L := L)]
  apply Algebra.adjoin_le
  rintro _ ⟨x, rfl⟩ m
  change f
    ((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)
      (UniversalEnvelopingAlgebra.ι R x)) m) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  exact f.map_lie x m

/-- A Lie-module homomorphism respects the induced universal-enveloping-algebra action. -/
noncomputable def toModuleHom (f : M →ₗ⁅R,L⁆ N) :
    M →ₗ[UniversalEnvelopingAlgebra R L] N where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro u m
    have hu : u ∈ commutingSubalgebra f := by
      rw [commutingSubalgebra_eq_top f]
      exact Set.mem_univ u
    exact hu m

@[simp]
theorem toModuleHom_apply (f : M →ₗ⁅R,L⁆ N) (m : M) : toModuleHom f m = f m := rfl

/-- A Lie-module equivalence respects the induced enveloping-algebra actions. -/
noncomputable def toLinearEquiv (e : M ≃ₗ⁅R,L⁆ N) :
    M ≃ₗ[UniversalEnvelopingAlgebra R L] N where
  toLinearMap := toModuleHom e.toLieModuleHom
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply

@[simp]
theorem toLinearEquiv_apply (e : M ≃ₗ⁅R,L⁆ N) (m : M) :
    toLinearEquiv e m = e m := rfl

theorem algebraMap_smul (r : R) (m : M) :
    (algebraMap R (UniversalEnvelopingAlgebra R L) r) • m = r • m := by
  change (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)
    (algebraMap R (UniversalEnvelopingAlgebra R L) r)) m = r • m
  rw [(UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)).commutes]
  rfl

theorem iota_smul (x : L) (m : M) :
    (UniversalEnvelopingAlgebra.ι R x) • m = ⁅x, m⁆ := by
  change (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)
    (UniversalEnvelopingAlgebra.ι R x)) m = ⁅x, m⁆
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- A map for the induced enveloping actions is a Lie-module homomorphism. -/
noncomputable def toLieModuleHom
    (f : M →ₗ[UniversalEnvelopingAlgebra R L] N) : M →ₗ⁅R,L⁆ N where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro r m
    rw [← algebraMap_smul (L := L), ← algebraMap_smul (L := L)]
    exact f.map_smul (algebraMap R (UniversalEnvelopingAlgebra R L) r) m
  map_lie' := by
    intro x m
    rw [← iota_smul (R := R) (L := L) (M := M) x m,
      ← iota_smul (R := R) (L := L) (M := N) x (f m)]
    exact f.map_smul (UniversalEnvelopingAlgebra.ι R x) m

/-- An equivalence for the induced enveloping actions is a Lie-module equivalence. -/
noncomputable def toLieModuleEquiv
    (e : M ≃ₗ[UniversalEnvelopingAlgebra R L] N) : M ≃ₗ⁅R,L⁆ N where
  toLieModuleHom := toLieModuleHom e.toLinearMap
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply

/-- Regard a submodule for the enveloping algebra as a Lie submodule. -/
noncomputable def toLieSubmodule
    (S : Submodule (UniversalEnvelopingAlgebra R L) M) : LieSubmodule R L M where
  carrier := S
  zero_mem' := S.zero_mem
  add_mem' := S.add_mem
  smul_mem' := by
    intro r m hm
    have h := S.smul_mem (algebraMap R (UniversalEnvelopingAlgebra R L) r) hm
    rwa [algebraMap_smul] at h
  lie_mem := by
    intro x m hm
    have h := S.smul_mem (UniversalEnvelopingAlgebra.ι R x) hm
    rwa [iota_smul] at h

private noncomputable def preservingSubalgebra (S : LieSubmodule R L M) :
    Subalgebra R (UniversalEnvelopingAlgebra R L) where
  carrier := {u | ∀ m, m ∈ S → u • m ∈ S}
  mul_mem' := by
    intro a b ha hb m hm
    rw [mul_smul]
    exact ha _ (hb _ hm)
  add_mem' := by
    intro a b ha hb m hm
    rw [add_smul]
    exact S.add_mem (ha _ hm) (hb _ hm)
  algebraMap_mem' := by
    intro r m hm
    rw [algebraMap_smul]
    exact S.smul_mem r hm

private theorem preservingSubalgebra_eq_top (S : LieSubmodule R L M) :
    preservingSubalgebra S = ⊤ := by
  apply top_unique
  rw [← adjoin_range_iota (R := R) (L := L)]
  apply Algebra.adjoin_le
  rintro _ ⟨x, rfl⟩ m hm
  rw [iota_smul]
  exact S.lie_mem hm

/-- Regard a Lie submodule as a submodule for the enveloping algebra. -/
noncomputable def toSubmodule (S : LieSubmodule R L M) :
    Submodule (UniversalEnvelopingAlgebra R L) M where
  carrier := S
  zero_mem' := S.zero_mem
  add_mem' := S.add_mem
  smul_mem' := by
    intro u m hm
    have hu : u ∈ preservingSubalgebra S := by
      rw [preservingSubalgebra_eq_top S]
      exact Set.mem_univ u
    exact hu m hm

/-- The two induced enveloping actions on a Lie submodule agree. -/
noncomputable def lieSubmoduleEquivToSubmodule (S : LieSubmodule R L M) :
    S ≃ₗ[UniversalEnvelopingAlgebra R L] toSubmodule S where
  toFun s := ⟨s, s.property⟩
  invFun s := ⟨s, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' u s := by
    apply Subtype.ext
    exact (toModuleHom S.incl).map_smul u s

/-- Lie submodules are exactly submodules for the induced enveloping-algebra action. -/
noncomputable def submoduleOrderIso :
    Submodule (UniversalEnvelopingAlgebra R L) M ≃o LieSubmodule R L M where
  toFun := toLieSubmodule
  invFun := toSubmodule
  left_inv := by
    intro S
    ext m
    rfl
  right_inv := by
    intro S
    ext m
    rfl
  map_rel_iff' := by
    intro S T
    rfl

theorem isSimpleModule_iff_isIrreducible [Nontrivial M] :
    IsSimpleModule (UniversalEnvelopingAlgebra R L) M ↔
      LieModule.IsIrreducible R L M := by
  rw [isSimpleModule_iff]
  exact submoduleOrderIso.isSimpleOrder_iff

theorem isSimpleModule_of_isIrreducible [Nontrivial M]
    (h : LieModule.IsIrreducible R L M) :
    IsSimpleModule (UniversalEnvelopingAlgebra R L) M :=
  isSimpleModule_iff_isIrreducible.mpr h

theorem toSubmodule_isSimple_of_isIrreducible (S : LieSubmodule R L M)
    [Nontrivial S] (h : LieModule.IsIrreducible R L S) :
    IsSimpleModule (UniversalEnvelopingAlgebra R L) (toSubmodule S) := by
  letI : IsSimpleModule (UniversalEnvelopingAlgebra R L) S :=
    isSimpleModule_of_isIrreducible h
  exact IsSimpleModule.congr (lieSubmoduleEquivToSubmodule S).symm

theorem LieModuleEquiv.isIrreducible_iff (e : M ≃ₗ⁅R,L⁆ N) :
    LieModule.IsIrreducible R L M ↔ LieModule.IsIrreducible R L N := by
  constructor
  · intro h
    letI : LieModule.IsIrreducible R L M := h
    letI : Nontrivial M := LieModule.nontrivial_of_isIrreducible R L M
    letI : IsSimpleModule (UniversalEnvelopingAlgebra R L) M :=
      isSimpleModule_of_isIrreducible h
    letI : IsSimpleModule (UniversalEnvelopingAlgebra R L) N :=
      IsSimpleModule.congr (toLinearEquiv e).symm
    letI : Nontrivial N := IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra R L) N
    exact isSimpleModule_iff_isIrreducible.mp inferInstance
  · intro h
    letI : LieModule.IsIrreducible R L N := h
    letI : Nontrivial N := LieModule.nontrivial_of_isIrreducible R L N
    letI : IsSimpleModule (UniversalEnvelopingAlgebra R L) N :=
      isSimpleModule_of_isIrreducible h
    letI : IsSimpleModule (UniversalEnvelopingAlgebra R L) M :=
      IsSimpleModule.congr (toLinearEquiv e)
    letI : Nontrivial M := IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra R L) M
    exact isSimpleModule_iff_isIrreducible.mp inferInstance

section FinrankOne

variable {K L' P : Type*} [Field K] [LieRing L']
  [AddCommGroup P] [Module K P] [LieRingModule L' P]

theorem isIrreducible_of_finrank_eq_one
    (hfin : Module.finrank K P = 1) : LieModule.IsIrreducible K L' P := by
  letI : IsSimpleModule K P := isSimpleModule_iff_finrank_eq_one.mpr hfin
  letI : Nontrivial P := IsSimpleModule.nontrivial K P
  apply LieModule.IsIrreducible.mk
  intro N hN
  apply LieSubmodule.toSubmodule_injective
  exact (IsSimpleOrder.eq_bot_or_eq_top (N : Submodule K P)).resolve_left (by
    intro hbot
    apply hN
    apply LieSubmodule.toSubmodule_injective
    simpa using hbot)

end FinrankOne

end Submission.EnvelopingModule
