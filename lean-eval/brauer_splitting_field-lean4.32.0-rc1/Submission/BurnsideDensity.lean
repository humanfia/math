import Submission.RankOneDescent

namespace Submission.Helpers

open scoped MonoidAlgebra

noncomputable section

section BurnsideDensity

variable {G V : Type} [Group G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Burnside's density theorem in the form needed here: an irreducible
finite-dimensional complex group representation has full matrix algebra as
the image of its complex group algebra. -/
theorem Representation.asAlgebraHom_surjective_of_irreducible
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho] :
    Function.Surjective rho.asAlgebraHom := by
  intro f
  let M := rho.asModule
  let D := Module.End ℂ[G] M
  have hD : Function.Bijective (algebraMap ℂ D) :=
    IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ
  let fM : M →ₗ[ℂ] M :=
    rho.asModuleEquiv.symm.toLinearMap.comp
      (f.comp rho.asModuleEquiv.toLinearMap)
  let fD : M →ₗ[D] M :=
    { toFun := fM
      map_add' := fM.map_add
      map_smul' := by
        intro d x
        obtain ⟨c, rfl⟩ := hD.2 d
        change fM (c • x) = c • fM x
        exact fM.map_smul c x }
  letI : Module.Finite D M :=
    Module.Finite.of_restrictScalars_finite ℂ D M
  obtain ⟨r, hr⟩ :=
    Module.Finite.toModuleEnd_moduleEnd_surjective (R := ℂ[G]) (M := M) fD
  refine ⟨r, ?_⟩
  apply LinearMap.ext
  intro v
  let x : M := rho.asModuleEquiv.symm v
  have hx := LinearMap.congr_fun hr x
  change r • x = fD x at hx
  calc
    rho.asAlgebraHom r v =
        rho.asModuleEquiv (r • x) := by
      rw [rho.asModuleEquiv_map_smul]
      simp [x]
    _ = rho.asModuleEquiv (fD x) := congrArg rho.asModuleEquiv hx
    _ = f v := by simp [fD, fM, x]

variable [Fintype G]

/-- The geometric half of the rank-one criterion: over `ℂ`, the group span
of an irreducible representation contains a rank-one endomorphism. -/
theorem exists_complex_groupSpan_rankOne
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho] :
    ∃ a : G → ℂ,
      Module.finrank ℂ
        (groupSpanOperator (RingHom.id ℂ) rho a).range = 1 := by
  letI : Nontrivial V :=
    (Representation.irreducible_iff_isSimpleModule_asModule rho).mp
      inferInstance |>.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨ell, hell⟩ := Module.Projective.exists_dual_eq_one ℂ hu
  let q : Module.End ℂ V := ell.smulRight u
  have hqrange : q.range = ℂ ∙ u := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    · apply Submodule.span_le.mpr
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨u, by simp [q, hell]⟩
  have hqrank : Module.finrank ℂ q.range = 1 := by
    rw [hqrange]
    exact finrank_span_singleton hu
  obtain ⟨r, hr⟩ :=
    Representation.asAlgebraHom_surjective_of_irreducible rho q
  let a : G → ℂ := fun g => r g
  refine ⟨a, ?_⟩
  have hop : groupSpanOperator (RingHom.id ℂ) rho a = q := by
    rw [← hr]
    simp [groupSpanOperator, a, Representation.asAlgebraHom_def,
      MonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  rw [hop]
  exact hqrank

end BurnsideDensity

end

end Submission.Helpers
