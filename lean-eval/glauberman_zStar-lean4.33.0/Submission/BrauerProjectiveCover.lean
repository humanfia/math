import Submission.BrauerProjectiveIdempotent
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Jacobson.Radical

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def brauerIrrepProjectiveIdeal
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Ideal (ModularGroupAlgebra G) :=
  Ideal.span {brauerIrrepProjectiveIdempotent φ}

noncomputable def brauerIrrepProjectiveProjection
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ModularGroupAlgebra G →ₗ[ModularGroupAlgebra G]
      brauerIrrepProjectiveIdeal φ :=
  (LinearMap.mulRight (ModularGroupAlgebra G)
    (brauerIrrepProjectiveIdempotent φ)).codRestrict
      (brauerIrrepProjectiveIdeal φ) (by
        intro x
        change x * brauerIrrepProjectiveIdempotent φ ∈
          Ideal.span {brauerIrrepProjectiveIdempotent φ}
        exact (Ideal.span {brauerIrrepProjectiveIdempotent φ}).smul_mem x
          (Ideal.mem_span_singleton_self _))

theorem brauerIrrepProjectiveProjection_apply
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (x : ModularGroupAlgebra G) :
    (brauerIrrepProjectiveProjection φ x : ModularGroupAlgebra G) =
      x * brauerIrrepProjectiveIdempotent φ :=
  rfl

theorem brauerIrrepProjectiveProjection_subtype
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (x : brauerIrrepProjectiveIdeal φ) :
    brauerIrrepProjectiveProjection φ x = x := by
  apply Subtype.ext
  change (x : ModularGroupAlgebra G) *
      brauerIrrepProjectiveIdempotent φ = x
  refine Submodule.span_induction (p := fun y _ ↦
    y * brauerIrrepProjectiveIdempotent φ = y) ?_ ?_ ?_ ?_ x.property
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact (brauerIrrepProjectiveIdempotent_isIdempotent φ).eq
  · simp
  · intro y z _ _ hy hz
    rw [add_mul, hy, hz]
  · intro a y _ hy
    change (a * y) * brauerIrrepProjectiveIdempotent φ = a * y
    rw [mul_assoc, hy]

noncomputable instance brauerIrrepProjectiveIdeal_projective
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Module.Projective (ModularGroupAlgebra G)
      (brauerIrrepProjectiveIdeal φ) :=
  Module.Projective.of_split
    (brauerIrrepProjectiveIdeal φ).subtype
    (brauerIrrepProjectiveProjection φ) (by
      apply LinearMap.ext
      intro x
      exact brauerIrrepProjectiveProjection_subtype φ x)

private theorem projectiveIdeal_quotient_mem_brauerIrrepIdeal
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (x : brauerIrrepProjectiveIdeal φ) :
    Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))
        (x : ModularGroupAlgebra G) ∈ brauerIrrepIdeal φ := by
  rw [brauerIrrepIdeal_eq_span_quotientIdempotent]
  refine Submodule.span_induction (p := fun y _ ↦
    Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G)) y ∈
      Ideal.span {brauerIrrepQuotientIdempotent φ}) ?_ ?_ ?_ ?_ x.property
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    rw [brauerIrrepProjectiveIdempotent_quotient]
    exact Ideal.mem_span_singleton_self _
  · simp
  · intro y z _ _ hy hz
    simpa using (Ideal.span {brauerIrrepQuotientIdempotent φ}).add_mem hy hz
  · intro a y _ hy
    change Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))
      (a * y) ∈ Ideal.span {brauerIrrepQuotientIdempotent φ}
    rw [map_mul]
    exact (Ideal.span {brauerIrrepQuotientIdempotent φ}).smul_mem
      (Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G)) a) hy

noncomputable def brauerIrrepProjectiveReduction
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerIrrepProjectiveIdeal φ →ₛₗ[
      Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))]
      brauerIrrepIdeal φ :=
  ((Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))).toSemilinearMap
    |>.domRestrict (brauerIrrepProjectiveIdeal φ)).codRestrict
      (brauerIrrepIdeal φ)
      (projectiveIdeal_quotient_mem_brauerIrrepIdeal φ)

theorem brauerIrrepProjectiveReduction_apply
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (x : brauerIrrepProjectiveIdeal φ) :
    (brauerIrrepProjectiveReduction φ x : ModularSemisimpleQuotient G) =
      Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))
        (x : ModularGroupAlgebra G) :=
  rfl

theorem brauerIrrepProjectiveReduction_surjective
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Function.Surjective (brauerIrrepProjectiveReduction φ) := by
  letI := brauerIrrepQuotientModule φ
  letI : IsSimpleModule (ModularSemisimpleQuotient G)
      (brauerIrrepIdeal φ) := brauerIrrepIdeal_isSimpleModule φ
  have hq : brauerIrrepQuotientIdempotent φ ≠ 0 := by
    intro hzero
    have hspan : Ideal.span {brauerIrrepQuotientIdempotent φ} = ⊥ := by
      simp [hzero]
    haveI : IsSimpleModule (ModularSemisimpleQuotient G)
        (Ideal.span {brauerIrrepQuotientIdempotent φ}) :=
      brauerIrrepQuotientIdempotent_span_isSimpleModule φ
    letI : Nontrivial (Ideal.span {brauerIrrepQuotientIdempotent φ}) :=
      IsSimpleModule.nontrivial (ModularSemisimpleQuotient G)
        (Ideal.span {brauerIrrepQuotientIdempotent φ})
    have hsub : Subsingleton
        (Ideal.span {brauerIrrepQuotientIdempotent φ}) := by
      rw [hspan]
      infer_instance
    exact not_subsingleton_iff_nontrivial.mpr inferInstance hsub
  have hmap : brauerIrrepProjectiveReduction φ ≠ 0 := by
    intro hzero
    let p : brauerIrrepProjectiveIdeal φ :=
      ⟨brauerIrrepProjectiveIdempotent φ,
        Ideal.mem_span_singleton_self _⟩
    have happ := LinearMap.congr_fun hzero p
    apply hq
    have hvalue := congrArg Subtype.val happ
    change Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))
      (brauerIrrepProjectiveIdempotent φ) = 0 at hvalue
    rw [brauerIrrepProjectiveIdempotent_quotient] at hvalue
    exact hvalue
  rcases IsSimpleOrder.eq_bot_or_eq_top
      (brauerIrrepProjectiveReduction φ).range with hbot | htop
  · exact (hmap (LinearMap.range_eq_bot.mp hbot)).elim
  · exact LinearMap.range_eq_top.mp htop

noncomputable def brauerIrrepProjectiveCover
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    letI := brauerIrrepQuotientModule φ
    brauerIrrepProjectiveIdeal φ →ₛₗ[
      Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))]
      (BrauerIrrepCarrier φ).ρ.asModule := by
  letI := brauerIrrepQuotientModule φ
  exact (brauerIrrepIdealEquiv φ).symm.toLinearMap.comp
    (brauerIrrepProjectiveReduction φ)

theorem brauerIrrepProjectiveCover_surjective
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    letI := brauerIrrepQuotientModule φ
    Function.Surjective (brauerIrrepProjectiveCover φ) := by
  letI := brauerIrrepQuotientModule φ
  exact (brauerIrrepIdealEquiv φ).symm.surjective.comp
    (brauerIrrepProjectiveReduction_surjective φ)

noncomputable def brauerIrrepProjectiveCoverLinear
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerIrrepProjectiveIdeal φ →ₗ[ModularGroupAlgebra G]
      (BrauerIrrepCarrier φ).ρ.asModule := by
  letI := brauerIrrepQuotientModule φ
  exact
    { toFun := brauerIrrepProjectiveCover φ
      map_add' := (brauerIrrepProjectiveCover φ).map_add
      map_smul' := fun a x ↦ by
        change brauerIrrepProjectiveCover φ (a • x) =
          (BrauerIrrepCarrier φ).ρ.asModuleEquiv
            (a • (BrauerIrrepCarrier φ).ρ.asModuleEquiv.symm
              (brauerIrrepProjectiveCover φ x))
        rw [map_smulₛₗ]
        rfl }

theorem brauerIrrepProjectiveCoverLinear_surjective
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Function.Surjective (brauerIrrepProjectiveCoverLinear φ) := by
  letI := brauerIrrepQuotientModule φ
  exact brauerIrrepProjectiveCover_surjective φ

theorem brauerIrrepProjectiveCoverLinear_ker
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    LinearMap.ker (brauerIrrepProjectiveCoverLinear φ) =
      Ring.jacobson (ModularGroupAlgebra G) •
        (⊤ : Submodule (ModularGroupAlgebra G)
          (brauerIrrepProjectiveIdeal φ)) := by
  apply le_antisymm
  · intro x hx
    have hsemilinear : brauerIrrepProjectiveCover φ x = 0 := hx
    letI := brauerIrrepQuotientModule φ
    have hreduction : brauerIrrepProjectiveReduction φ x = 0 := by
      change (brauerIrrepIdealEquiv φ).symm
        (brauerIrrepProjectiveReduction φ x) = 0 at hsemilinear
      exact (LinearEquiv.map_eq_zero_iff
        (brauerIrrepIdealEquiv φ).symm).mp hsemilinear
    have hquotient : Ideal.Quotient.mk
        (Ring.jacobson (ModularGroupAlgebra G))
        (x : ModularGroupAlgebra G) = 0 := by
      simpa only [brauerIrrepProjectiveReduction_apply,
        Submodule.coe_zero] using congrArg Subtype.val hreduction
    have hxJacobson : (x : ModularGroupAlgebra G) ∈
        Ring.jacobson (ModularGroupAlgebra G) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hquotient
    let p : brauerIrrepProjectiveIdeal φ :=
      ⟨brauerIrrepProjectiveIdempotent φ,
        Ideal.mem_span_singleton_self _⟩
    have hsmul : (x : ModularGroupAlgebra G) • p ∈
        Ring.jacobson (ModularGroupAlgebra G) •
          (⊤ : Submodule (ModularGroupAlgebra G)
            (brauerIrrepProjectiveIdeal φ)) :=
      Submodule.smul_mem_smul hxJacobson Submodule.mem_top
    have hxp : (x : ModularGroupAlgebra G) • p = x := by
      apply Subtype.ext
      change (x : ModularGroupAlgebra G) *
        brauerIrrepProjectiveIdempotent φ = x
      exact congrArg Subtype.val
        (brauerIrrepProjectiveProjection_subtype φ x)
    rwa [hxp] at hsmul
  · apply Submodule.smul_le.mpr
    intro a ha x _
    rw [LinearMap.mem_ker]
    rw [map_smul]
    have haAnn : a ∈ Module.annihilator (ModularGroupAlgebra G)
        (BrauerIrrepCarrier φ).ρ.asModule :=
      (Module.isTorsionBySet_iff_subset_annihilator _ _).mp
        (brauerIrrepCarrier_isTorsionByJacobson φ) ha
    exact Module.mem_annihilator.mp haAnn _

def IsSuperfluousSubmodule
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (K : Submodule R M) : Prop :=
  ∀ N : Submodule R M, N ⊔ K = ⊤ → N = ⊤

theorem jacobson_smul_top_isSuperfluous
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    IsSuperfluousSubmodule
      (Ring.jacobson R • (⊤ : Submodule R M)) := by
  intro N hN
  rcases IsCoatomic.eq_top_or_exists_le_coatom N with htop | ⟨C, hC, hNC⟩
  · exact htop
  · have hJacobson : Module.jacobson R M ≤ C := by
      rw [Module.jacobson]
      exact sInf_le hC
    have hle : (⊤ : Submodule R M) ≤ C := by
      rw [← hN]
      exact sup_le hNC
        ((Ring.jacobson_smul_top_le R M).trans hJacobson)
    exact (hC.1 (top_unique hle)).elim

def IsProjectiveCoverMap
    {R P M : Type*} [Ring R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (f : P →ₗ[R] M) : Prop :=
  Module.Projective R P ∧
    Function.Surjective f ∧
      IsSuperfluousSubmodule (LinearMap.ker f)

theorem brauerIrrepProjectiveCoverLinear_isProjectiveCover
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsProjectiveCoverMap (brauerIrrepProjectiveCoverLinear φ) := by
  haveI : Module.Finite (ModularGroupAlgebra G)
      (brauerIrrepProjectiveIdeal φ) := by
    rw [Module.Finite.iff_fg]
    exact Submodule.fg_span (Set.finite_singleton _)
  refine ⟨inferInstance, brauerIrrepProjectiveCoverLinear_surjective φ, ?_⟩
  rw [brauerIrrepProjectiveCoverLinear_ker]
  exact jacobson_smul_top_isSuperfluous

end

end Submission
