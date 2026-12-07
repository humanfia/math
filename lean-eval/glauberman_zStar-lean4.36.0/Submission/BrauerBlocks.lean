import Submission.OrdinaryCharacters

set_option linter.style.haveILetI false

namespace Submission

open CategoryTheory

abbrev ModularGroupAlgebra (G : Type*) [Group G] :=
  MonoidAlgebra BrauerField G

abbrev ModularSemisimpleQuotient (G : Type*) [Group G] :=
  ModularGroupAlgebra G ⧸ Ring.jacobson (ModularGroupAlgebra G)

noncomputable instance modularGroupAlgebraIsArtinian
    (G : Type*) [Group G] [Finite G] : IsArtinianRing (ModularGroupAlgebra G) :=
  IsArtinianRing.of_finite BrauerField (ModularGroupAlgebra G)

noncomputable abbrev BrauerIrrepCarrier
    {G : Type*} [Group G] (φ : BrauerIrrep G) :=
  (forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj φ.rep

theorem brauerIrrepCarrier_isSimpleModule
    {G : Type*} [Group G] (φ : BrauerIrrep G) :
    IsSimpleModule (ModularGroupAlgebra G)
      (BrauerIrrepCarrier φ).ρ.asModule := by
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  exact IrrepIndex.rep_isIrreducible φ

theorem brauerIrrepCarrier_isTorsionByJacobson
    {G : Type*} [Group G] (φ : BrauerIrrep G) :
    Module.IsTorsionBySet (ModularGroupAlgebra G)
      (BrauerIrrepCarrier φ).ρ.asModule
      (Ring.jacobson (ModularGroupAlgebra G)) := by
  letI : IsSimpleModule (ModularGroupAlgebra G)
      (BrauerIrrepCarrier φ).ρ.asModule :=
    brauerIrrepCarrier_isSimpleModule φ
  rw [Module.isTorsionBySet_iff_subset_annihilator]
  exact IsSemisimpleModule.jacobson_le_annihilator
    (ModularGroupAlgebra G) (BrauerIrrepCarrier φ).ρ.asModule

@[implicit_reducible]
noncomputable def brauerIrrepQuotientModule
    {G : Type*} [Group G] (φ : BrauerIrrep G) :
    Module (ModularSemisimpleQuotient G)
      (BrauerIrrepCarrier φ).ρ.asModule :=
  (brauerIrrepCarrier_isTorsionByJacobson φ).module

theorem brauerIrrepCarrier_isSimpleQuotientModule
    {G : Type*} [Group G] (φ : BrauerIrrep G) :
    letI := brauerIrrepQuotientModule φ
    IsSimpleModule (ModularSemisimpleQuotient G)
      (BrauerIrrepCarrier φ).ρ.asModule := by
  let htorsion := brauerIrrepCarrier_isTorsionByJacobson φ
  letI := brauerIrrepQuotientModule φ
  exact (htorsion.semilinearMap.isSimpleModule_iff_of_bijective
    Function.bijective_id).mp (brauerIrrepCarrier_isSimpleModule φ)

theorem exists_brauerIrrepIdeal
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    letI := brauerIrrepQuotientModule φ
    ∃ I : Ideal (ModularSemisimpleQuotient G),
      Nonempty ((BrauerIrrepCarrier φ).ρ.asModule ≃ₗ[
        ModularSemisimpleQuotient G] I) := by
  letI := brauerIrrepQuotientModule φ
  letI : IsSimpleModule (ModularSemisimpleQuotient G)
      (BrauerIrrepCarrier φ).ρ.asModule :=
    brauerIrrepCarrier_isSimpleQuotientModule φ
  exact IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule
    (ModularSemisimpleQuotient G) (BrauerIrrepCarrier φ).ρ.asModule

noncomputable def brauerIrrepIdeal
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Ideal (ModularSemisimpleQuotient G) := by
  letI := brauerIrrepQuotientModule φ
  exact Classical.choose (exists_brauerIrrepIdeal φ)

noncomputable def brauerIrrepIdealEquiv
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    letI := brauerIrrepQuotientModule φ
    (BrauerIrrepCarrier φ).ρ.asModule ≃ₗ[ModularSemisimpleQuotient G]
      brauerIrrepIdeal φ := by
  letI := brauerIrrepQuotientModule φ
  exact Classical.choice (Classical.choose_spec (exists_brauerIrrepIdeal φ))

theorem brauerIrrepIdeal_isSimpleModule
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsSimpleModule (ModularSemisimpleQuotient G) (brauerIrrepIdeal φ) := by
  letI := brauerIrrepQuotientModule φ
  letI : IsSimpleModule (ModularSemisimpleQuotient G)
      (BrauerIrrepCarrier φ).ρ.asModule :=
    brauerIrrepCarrier_isSimpleQuotientModule φ
  exact (brauerIrrepIdealEquiv φ).isSimpleModule_iff.mp inferInstance

private noncomputable def brauerIrrepIsotypicComponent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Submodule (ModularSemisimpleQuotient G)
      (ModularSemisimpleQuotient G) := by
  letI := brauerIrrepQuotientModule φ
  exact isotypicComponent (ModularSemisimpleQuotient G)
    (ModularSemisimpleQuotient G) (BrauerIrrepCarrier φ).ρ.asModule

private theorem brauerIrrepIsotypicComponent_mem
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerIrrepIsotypicComponent φ ∈
      isotypicComponents (ModularSemisimpleQuotient G)
        (ModularSemisimpleQuotient G) := by
  letI := brauerIrrepQuotientModule φ
  refine ⟨brauerIrrepIdeal φ, brauerIrrepIdeal_isSimpleModule φ, ?_⟩
  exact (brauerIrrepIdealEquiv φ).isotypicComponent_eq

private noncomputable def brauerIrrepSemisimpleComponent
    (G : Type*) [Group G] [Finite G] :
    BrauerIrrep G →
      isotypicComponents (ModularSemisimpleQuotient G)
        (ModularSemisimpleQuotient G) :=
  fun φ ↦ ⟨brauerIrrepIsotypicComponent φ,
    brauerIrrepIsotypicComponent_mem φ⟩

private noncomputable instance modularSemisimpleComponentsFintype
    (G : Type*) [Group G] [Finite G] :
    Fintype (isotypicComponents (ModularSemisimpleQuotient G)
      (ModularSemisimpleQuotient G)) :=
  Fintype.ofFinite _

private theorem brauerIrrepSemisimpleComponent_injective
    (G : Type*) [Group G] [Finite G] :
    Function.Injective (brauerIrrepSemisimpleComponent G) := by
  intro φ ψ hφψ
  letI := brauerIrrepQuotientModule φ
  letI := brauerIrrepQuotientModule ψ
  letI : IsSimpleModule (ModularSemisimpleQuotient G)
      (BrauerIrrepCarrier φ).ρ.asModule :=
    brauerIrrepCarrier_isSimpleQuotientModule φ
  letI : IsSimpleModule (ModularSemisimpleQuotient G)
      (BrauerIrrepCarrier ψ).ρ.asModule :=
    brauerIrrepCarrier_isSimpleQuotientModule ψ
  letI : IsSimpleModule (ModularSemisimpleQuotient G)
      (brauerIrrepIdeal φ) := brauerIrrepIdeal_isSimpleModule φ
  have hcomponents : brauerIrrepIsotypicComponent φ =
      brauerIrrepIsotypicComponent ψ :=
    congrArg Subtype.val hφψ
  have hcomponents' :
      isotypicComponent (ModularSemisimpleQuotient G)
          (ModularSemisimpleQuotient G) (BrauerIrrepCarrier φ).ρ.asModule =
        isotypicComponent (ModularSemisimpleQuotient G)
          (ModularSemisimpleQuotient G) (BrauerIrrepCarrier ψ).ρ.asModule := by
    exact hcomponents
  have hideal_le : (brauerIrrepIdeal φ : Submodule
      (ModularSemisimpleQuotient G) (ModularSemisimpleQuotient G)) ≤
      brauerIrrepIsotypicComponent ψ := by
    change (brauerIrrepIdeal φ : Submodule
      (ModularSemisimpleQuotient G) (ModularSemisimpleQuotient G)) ≤
      isotypicComponent (ModularSemisimpleQuotient G)
        (ModularSemisimpleQuotient G) (BrauerIrrepCarrier ψ).ρ.asModule
    rw [← hcomponents']
    rw [(brauerIrrepIdealEquiv φ).isotypicComponent_eq]
    exact Submodule.le_isotypicComponent (brauerIrrepIdeal φ)
  have hideal_equiv : Nonempty ((brauerIrrepIdeal φ) ≃ₗ[
      ModularSemisimpleQuotient G] (BrauerIrrepCarrier ψ).ρ.asModule) :=
    isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent
        (ModularSemisimpleQuotient G) (ModularSemisimpleQuotient G)
          (BrauerIrrepCarrier ψ).ρ.asModule)
      (brauerIrrepIdeal φ) hideal_le
  let eQuotient : (BrauerIrrepCarrier φ).ρ.asModule ≃ₗ[
      ModularSemisimpleQuotient G] (BrauerIrrepCarrier ψ).ρ.asModule :=
    (brauerIrrepIdealEquiv φ).trans hideal_equiv.some
  letI : IsScalarTower (ModularGroupAlgebra G)
      (ModularSemisimpleQuotient G) (BrauerIrrepCarrier φ).ρ.asModule :=
    (brauerIrrepCarrier_isTorsionByJacobson φ).isScalarTower
  letI : IsScalarTower (ModularGroupAlgebra G)
      (ModularSemisimpleQuotient G) (BrauerIrrepCarrier ψ).ρ.asModule :=
    (brauerIrrepCarrier_isTorsionByJacobson ψ).isScalarTower
  let eGroupAlgebra := eQuotient.restrictScalars (ModularGroupAlgebra G)
  exact IrrepIndex.eq_of_rep_asModule_linearEquiv eGroupAlgebra

theorem card_brauerIrrep_le_card_semisimple_components
    (G : Type*) [Group G] [Finite G] :
    Fintype.card (BrauerIrrep G) ≤
      Fintype.card (isotypicComponents
        (ModularSemisimpleQuotient G) (ModularSemisimpleQuotient G)) := by
  classical
  exact Fintype.card_le_of_injective (brauerIrrepSemisimpleComponent G)
    (brauerIrrepSemisimpleComponent_injective G)

def BrauerClassFunctions (G : Type*) [Group G] :
    Submodule ℂ (TwoRegularElements G → ℂ) where
  carrier := {f | ∀ a : G, ∀ g : TwoRegularElements G,
    f ⟨a * (g : G) * a⁻¹, (isTwoRegular_conj_iff a g).2 g.property⟩ = f g}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a x
    simp only [Pi.add_apply]
    rw [hf a x, hg a x]
  smul_mem' := by
    intro c f hf a x
    simp only [Pi.smul_apply]
    rw [hf a x]

def twoRegularIsConjSetoid (G : Type*) [Group G] :
    Setoid (TwoRegularElements G) where
  r x y := IsConj (x : G) (y : G)
  iseqv := ⟨fun x ↦ IsConj.refl (x : G),
    fun h ↦ h.symm, fun hxy hyz ↦ hxy.trans hyz⟩

abbrev TwoRegularConjClasses (G : Type*) [Group G] :=
  Quotient (twoRegularIsConjSetoid G)

noncomputable instance instFintypeTwoRegularConjClasses
    (G : Type*) [Group G] [Finite G] : Fintype (TwoRegularConjClasses G) :=
  Fintype.ofFinite _

noncomputable def brauerClassFunctionsEquivConjClasses
    (G : Type*) [Group G] :
    (TwoRegularConjClasses G → ℂ) ≃ₗ[ℂ] BrauerClassFunctions G where
  toFun f := ⟨fun g ↦ f (Quotient.mk (twoRegularIsConjSetoid G) g), by
    intro a g
    apply congrArg f
    apply Quotient.sound
    exact (isConj_iff.mpr ⟨a, rfl⟩).symm⟩
  invFun f := Quotient.lift f.1 fun x y hxy ↦ by
    change IsConj (x : G) (y : G) at hxy
    obtain ⟨a, ha⟩ := isConj_iff.mp hxy
    exact (f.2 a x).symm.trans (congrArg f.1 (Subtype.ext ha))
  left_inv f := by
    funext x
    exact Quotient.inductionOn x fun _ ↦ rfl
  right_inv f := by
    apply Subtype.ext
    funext x
    rfl
  map_add' f g := by
    apply Subtype.ext
    funext x
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    rfl

theorem finrank_brauerClassFunctions_eq_card_conjClasses
    (G : Type*) [Group G] [Finite G] :
    Module.finrank ℂ (BrauerClassFunctions G) =
      Fintype.card (TwoRegularConjClasses G) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  rw [← Module.finrank_fintype_fun_eq_card ℂ]
  exact (brauerClassFunctionsEquivConjClasses G).finrank_eq.symm

noncomputable def brauerIrrepClassFunction
    {G : Type*} [Group G] (φ : BrauerIrrep G) : BrauerClassFunctions G :=
  ⟨φ.character, brauerCharacter_conj φ.rep⟩

noncomputable def brauerClassFunctionOfRep
    {G : Type*} [Group G] (V : FDRep BrauerField G) :
    BrauerClassFunctions G :=
  ⟨brauerCharacter V, brauerCharacter_conj V⟩

theorem brauerClassFunctionOfRep_mem_span
    {G : Type*} [Group G] [Finite G] (V : FDRep BrauerField G) :
    brauerClassFunctionOfRep V ∈
      Submodule.span ℂ (Set.range (brauerIrrepClassFunction (G := G))) := by
  classical
  generalize hdim : Module.finrank BrauerField V = n
  revert V
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro V hdim
      by_cases hn : n = 0
      · have hfinrank : Module.finrank BrauerField V = 0 := hdim.trans hn
        haveI : Subsingleton V := Module.finrank_zero_iff.mp hfinrank
        have hzero : brauerClassFunctionOfRep V = 0 := by
          apply Subtype.ext
          funext g
          have hrho : FDRep.ρ V (g : G) = 0 := Subsingleton.elim _ _
          simp [brauerClassFunctionOfRep, brauerCharacter,
            modularEigenvalues, hrho, hfinrank]
        rw [hzero]
        exact Submodule.zero_mem _
      · let A := ModularGroupAlgebra G
        let R := (forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V
        let M := R.ρ.asModule
        letI : Module.Finite BrauerField M := by
          change Module.Finite BrauerField V
          infer_instance
        letI : IsArtinian BrauerField M := inferInstance
        letI : IsArtinian A M := isArtinian_of_tower BrauerField inferInstance
        haveI : Nontrivial M := by
          rw [← not_subsingleton_iff_nontrivial]
          intro hsub
          haveI : Subsingleton V := hsub
          have : Module.finrank BrauerField V = 0 :=
            Module.finrank_eq_zero_of_subsingleton BrauerField V
          exact hn (hdim ▸ this)
        obtain ⟨S, hS⟩ := IsAtomic.exists_atom
          (α := Submodule A M)
        haveI hSsimple : IsSimpleModule A S :=
          isSimpleModule_iff_isAtom.mpr hS
        let W : Subrepresentation (FDRep.ρ V) :=
          Subrepresentation.ofSubmodule' S
        letI : Module.Finite BrauerField S :=
          Module.Finite.of_injective
            (S.subtype.restrictScalars BrauerField) S.injective_subtype
        let Vsub : FDRep BrauerField G := brauerSubrepresentation V W
        let Vquot : FDRep BrauerField G := brauerQuotientRepresentation V W
        have hWirreducible :
            Representation.IsIrreducible W.toRepresentation := by
          rw [Representation.irreducible_iff_isSimpleModule_asModule]
          let iRep : Rep.of W.toRepresentation ⟶ R :=
            Rep.ofHom
              { toLinearMap := W.toSubmodule.subtype
                isIntertwining' := by
                  intro g
                  ext x
                  rfl }
          let iA : W.toRepresentation.asModule →ₗ[A] M :=
            (Rep.toModuleMonoidAlgebra.map iRep).hom
          let iS : W.toRepresentation.asModule →ₗ[A] S :=
            iA.codRestrict S fun x ↦ x.property
          have hiS : Function.Bijective iS := by
            constructor
            · intro x y hxy
              apply W.toRepresentation.asModuleEquiv.injective
              apply Subtype.ext
              exact congrArg Subtype.val hxy
            · intro y
              refine ⟨W.toRepresentation.asModuleEquiv.symm
                ⟨y.1, y.2⟩, ?_⟩
              apply Subtype.ext
              rfl
          let e : W.toRepresentation.asModule ≃ₗ[A] S :=
            LinearEquiv.ofBijective iS hiS
          exact IsSimpleModule.congr e
        haveI hVsubSimple : CategoryTheory.Simple Vsub :=
          simple_fdRep_of_isIrreducible W.toRepresentation hWirreducible
        let φ : BrauerIrrep G :=
          IrrepIndex.mk (⟨Vsub, hVsubSimple⟩ : SimpleFDRep BrauerField G)
        have hsubIso : Nonempty (φ.rep ≅ Vsub) :=
          IrrepIndex.rep_mk_iso
            (⟨Vsub, hVsubSimple⟩ : SimpleFDRep BrauerField G)
        have hsubCharacter : brauerClassFunctionOfRep Vsub =
            brauerIrrepClassFunction φ := by
          apply Subtype.ext
          exact brauerCharacter_iso hsubIso.some |>.symm
        have hsubSpan : brauerClassFunctionOfRep Vsub ∈
            Submodule.span ℂ
              (Set.range (brauerIrrepClassFunction (G := G))) := by
          rw [hsubCharacter]
          exact Submodule.subset_span (Set.mem_range_self φ)
        have hSne : S ≠ ⊥ := hS.ne_bot
        have hSpos : 0 < Module.finrank BrauerField S := by
          rw [Module.finrank_pos_iff_of_free]
          exact Submodule.nontrivial_iff_ne_bot.mpr hSne
        have hquotlt : Module.finrank BrauerField Vquot < n := by
          change Module.finrank BrauerField (V ⧸ W.toSubmodule) < n
          have hsum := W.toSubmodule.finrank_quotient_add_finrank
          change Module.finrank BrauerField (V ⧸ W.toSubmodule) +
            Module.finrank BrauerField W.toSubmodule =
              Module.finrank BrauerField V at hsum
          have hWfinrank : Module.finrank BrauerField W.toSubmodule =
              Module.finrank BrauerField S := rfl
          rw [hWfinrank, hdim] at hsum
          omega
        have hquotSpan : brauerClassFunctionOfRep Vquot ∈
            Submodule.span ℂ
              (Set.range (brauerIrrepClassFunction (G := G))) :=
          ih _ hquotlt Vquot rfl
        have hadd : brauerClassFunctionOfRep V =
            brauerClassFunctionOfRep Vsub +
              brauerClassFunctionOfRep Vquot := by
          apply Subtype.ext
          funext g
          exact brauerCharacter_subrepresentation_add_quotient V W g
        rw [hadd]
        exact Submodule.add_mem _ hsubSpan hquotSpan

noncomputable def brauerCharacterTable
    (G : Type*) [Group G] [Finite G] :
    (BrauerIrrep G → ℂ) →ₗ[ℂ] BrauerClassFunctions G :=
  Fintype.linearCombination ℂ (brauerIrrepClassFunction (G := G))

theorem brauerIrrep_linearIndependent_iff_table_injective
    (G : Type*) [Group G] [Finite G] :
    LinearIndependent ℂ (brauerIrrepClassFunction (G := G)) ↔
      Function.Injective (brauerCharacterTable G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have hzero : brauerCharacterTable G (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    have hcoeff : ∀ i, (a - b) i = 0 := h (a - b) (by
      simpa [brauerCharacterTable, Fintype.linearCombination_apply] using hzero)
    funext i
    exact sub_eq_zero.mp (hcoeff i)
  · intro h a ha i
    have hzero : brauerCharacterTable G a = 0 := by
      simpa [brauerCharacterTable, Fintype.linearCombination_apply] using ha
    have ha0 : a = 0 := h (by simpa using hzero)
    exact congrFun ha0 i

theorem brauerIrrep_span_eq_top_iff_table_surjective
    (G : Type*) [Group G] [Finite G] :
    Submodule.span ℂ (Set.range (brauerIrrepClassFunction (G := G))) = ⊤ ↔
      Function.Surjective (brauerCharacterTable G) := by
  rw [← LinearMap.range_eq_top]
  change Submodule.span ℂ (Set.range (brauerIrrepClassFunction (G := G))) = ⊤ ↔
    (Fintype.linearCombination ℂ
      (brauerIrrepClassFunction (G := G))).range = ⊤
  rw [Fintype.range_linearCombination]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem exists_component_algEquiv_matrix
    (G : Type*) [Group G] [Finite G] :
    let R := ModularSemisimpleQuotient G
    ∃ (d : isotypicComponents R R → ℕ),
      (∀ c, NeZero (d c)) ∧
      Nonempty (R ≃ₐ[BrauerField] ∀ c,
        Matrix (Fin (d c)) (Fin (d c)) BrauerField) := by
  classical
  dsimp only
  let R := ModularSemisimpleQuotient G
  choose d hd S hS hsimple e using fun c : isotypicComponents R R ↦
    (IsIsotypic.isotypicComponents c.2).submodule_linearEquiv_fun
  let eEnd : Module.End R R ≃ₐ[BrauerField]
      ∀ c, Matrix (Fin (d c)) (Fin (d c)) (Module.End R (S c)) :=
    (IsSemisimpleModule.endAlgEquiv BrauerField R R).trans
      (AlgEquiv.piCongrRight fun c =>
        ((e c).some.conjAlgEquiv BrauerField).trans
          (endVecAlgEquivMatrixEnd (Fin (d c)) BrauerField R (S c)))
  let D : isotypicComponents R R → Type _ :=
    fun c => (Module.End R (S c))ᵐᵒᵖ
  let eRing : R ≃ₐ[BrauerField]
      ∀ c, Matrix (Fin (d c)) (Fin (d c)) (D c) :=
    (AlgEquiv.opOp BrauerField R).trans <|
      (AlgEquiv.op ((AlgEquiv.moduleEndSelf BrauerField).trans eEnd)).trans <|
        (AlgEquiv.piMulOpposite BrauerField _).trans <|
          AlgEquiv.piCongrRight fun _ => AlgEquiv.mopMatrix.symm
  have hWhole : Module.Finite BrauerField
      (∀ c, Matrix (Fin (d c)) (Fin (d c)) (D c)) :=
    Module.Finite.equiv eRing.toLinearEquiv
  letI : Module.Finite BrauerField
      (∀ c, Matrix (Fin (d c)) (Fin (d c)) (D c)) := hWhole
  have hfinite (c : isotypicComponents R R) :
      Module.Finite BrauerField (D c) := by
    let l := Matrix.entryLinearMap BrauerField (D c) (0 : Fin (d c)) (0 : Fin (d c)) ∘ₗ
      LinearMap.proj (R := BrauerField)
        (φ := fun c => Matrix (Fin (d c)) (Fin (d c)) (D c)) c
    exact Module.Finite.of_surjective l fun x =>
      ⟨fun j _ _ => Function.update (fun _ => 0) c x j, by
        change Function.update (fun _ => (0 : D c)) c x c = x
        simp [Function.update]⟩
  let eScalar (c : isotypicComponents R R) : D c ≃ₐ[BrauerField] BrauerField := by
    letI : Module.Finite BrauerField (D c) := hfinite c
    letI : Algebra.IsIntegral BrauerField (D c) := Algebra.IsIntegral.of_finite _ _
    exact (AlgEquiv.ofBijective (Algebra.ofId BrauerField (D c))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let eFinal : R ≃ₐ[BrauerField]
      ∀ c, Matrix (Fin (d c)) (Fin (d c)) BrauerField :=
    eRing.trans (AlgEquiv.piCongrRight fun c => AlgEquiv.mapMatrix (eScalar c))
  exact ⟨d, hd, ⟨eFinal⟩⟩
private noncomputable def componentMatrixSize
    (G : Type*) [Group G] [Finite G] :
    isotypicComponents (ModularSemisimpleQuotient G)
      (ModularSemisimpleQuotient G) → ℕ :=
  Classical.choose (exists_component_algEquiv_matrix G)

private noncomputable instance componentMatrixSizeNeZero
    (G : Type*) [Group G] [Finite G]
    (c : isotypicComponents (ModularSemisimpleQuotient G)
      (ModularSemisimpleQuotient G)) :
    NeZero (componentMatrixSize G c) :=
  (Classical.choose_spec (exists_component_algEquiv_matrix G)).1 c

private noncomputable def componentMatrixEquiv
    (G : Type*) [Group G] [Finite G] :
    ModularSemisimpleQuotient G ≃ₐ[BrauerField]
      ∀ c, Matrix (Fin (componentMatrixSize G c))
        (Fin (componentMatrixSize G c)) BrauerField :=
  Classical.choice
    (Classical.choose_spec (exists_component_algEquiv_matrix G)).2

private noncomputable def semisimpleComponentTrace
    (G : Type*) [Group G] [Finite G]
    (c : isotypicComponents (ModularSemisimpleQuotient G)
      (ModularSemisimpleQuotient G)) :
    ModularSemisimpleQuotient G →ₗ[BrauerField] BrauerField :=
  Matrix.traceLinearMap (Fin (componentMatrixSize G c))
    BrauerField BrauerField ∘ₗ
  LinearMap.proj (R := BrauerField)
    (φ := fun c => Matrix (Fin (componentMatrixSize G c))
      (Fin (componentMatrixSize G c)) BrauerField) c ∘ₗ
  (componentMatrixEquiv G).toLinearMap

private theorem semisimpleComponentTrace_linearIndependent
    (G : Type*) [Group G] [Finite G] :
    LinearIndependent BrauerField (semisimpleComponentTrace G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hcoeff c
  let matrixUnit : Matrix (Fin (componentMatrixSize G c))
      (Fin (componentMatrixSize G c)) BrauerField :=
    Matrix.single 0 0 1
  let componentUnit : ∀ j, Matrix (Fin (componentMatrixSize G j))
      (Fin (componentMatrixSize G j)) BrauerField :=
    Pi.single c matrixUnit
  let x : ModularSemisimpleQuotient G :=
    (componentMatrixEquiv G).symm componentUnit
  have hx := congrArg
    (fun f : ModularSemisimpleQuotient G →ₗ[BrauerField] BrauerField => f x)
    hcoeff
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply, semisimpleComponentTrace, LinearMap.comp_apply] at hx
  change (∑ i, coeff i * Matrix.trace ((componentMatrixEquiv G x) i)) = 0 at hx
  have heq : componentMatrixEquiv G x = componentUnit :=
    (componentMatrixEquiv G).apply_symm_apply componentUnit
  rw [heq] at hx
  simp only [componentUnit] at hx
  rw [Finset.sum_eq_single c] at hx
  · simpa [matrixUnit] using hx
  · intro j _ hj
    simp [hj]
  · simp

private theorem sum_involution_char_two
    {X K : Type*} [Fintype X] [DecidableEq X]
    [CommRing K] [CharP K 2]
    (σ : X → X) (hσ : Function.Involutive σ)
    (v : X → K) (hv : ∀ x, v (σ x) = v x) :
    (∑ x, v x) = ∑ x, if σ x = x then v x else 0 := by
  classical
  have hzero : (∑ x : X, if σ x = x then 0 else v x) = 0 := by
    have hsum := Finset.sum_involution
      (s := (Finset.univ : Finset X))
      (f := fun x ↦ if σ x = x then 0 else v x)
      (fun x _ ↦ σ x)
      (by
        intro x _
        by_cases hx : σ x = x
        · simp [hx]
        · have hσx : σ (σ x) ≠ σ x := by
            rw [hσ x]
            exact Ne.symm hx
          rw [if_neg hx, if_neg hσx, hv]
          exact CharTwo.add_self_eq_zero (v x))
      (by
        intro x _ hx
        by_contra hfix
        exact hx (by simp [hfix]))
      (by simp)
      (by
        intro x _
        exact hσ x)
    simpa using hsum
  calc
    (∑ x, v x) =
        ∑ x, ((if σ x = x then v x else 0) +
          (if σ x = x then 0 else v x)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : σ x = x <;> simp [hx]
    _ = (∑ x, if σ x = x then v x else 0) +
        (∑ x, if σ x = x then 0 else v x) :=
      Finset.sum_add_distrib
    _ = ∑ x, if σ x = x then v x else 0 := by
      rw [hzero, add_zero]

private theorem matrix_trace_sq_eq_sq_trace
    {n K : Type*} [Fintype n] [DecidableEq n]
    [CommRing K] [CharP K 2] (A : Matrix n n K) :
    Matrix.trace (A ^ 2) = Matrix.trace A ^ 2 := by
  classical
  rw [pow_two, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type (fun x : n × n => A x.1 x.2 * A x.2 x.1)]
  rw [sum_involution_char_two Prod.swap (by
    rintro ⟨i, j⟩
    rfl) (fun x : n × n => A x.1 x.2 * A x.2 x.1) (by
      rintro ⟨i, j⟩
      simp only [Prod.swap_prod_mk]
      rw [mul_comm])]
  have hfixed :
      (∑ x : n × n, if Prod.swap x = x then
        A x.1 x.2 * A x.2 x.1 else 0) = ∑ i : n, A i i * A i i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Prod.swap_prod_mk, Prod.mk.injEq]
    simp_rw [show ∀ j : n, (j = i ∧ i = j) = (j = i) by simp]
    exact Fintype.sum_ite_eq' i (fun j : n => A i j * A j i)
  rw [hfixed]
  have hfrob := map_sum (frobenius K 2) (fun i : n => A i i) Finset.univ
  simpa only [frobenius_def, pow_two] using hfrob.symm

private theorem matrix_trace_two_pow_eq_trace_pow
    {n K : Type*} [Fintype n] [DecidableEq n]
    [CommRing K] [CharP K 2] (A : Matrix n n K) (a : ℕ) :
    Matrix.trace (A ^ (2 ^ a)) = Matrix.trace A ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
      calc
        Matrix.trace (A ^ (2 ^ (a + 1))) =
            Matrix.trace ((A ^ (2 ^ a)) ^ 2) := by rw [pow_succ, pow_mul]
        _ = Matrix.trace (A ^ (2 ^ a)) ^ 2 := matrix_trace_sq_eq_sq_trace _
        _ = (Matrix.trace A ^ (2 ^ a)) ^ 2 := by rw [ih]
        _ = Matrix.trace A ^ (2 ^ (a + 1)) := by
          rw [← pow_mul, pow_succ]

private noncomputable def twoRegularPartExponent
    {G : Type*} [Group G] [Finite G] (g : G) : ℕ :=
  let n := orderOf g
  let q := ordProj[2] n
  let m := ordCompl[2] n
  let hcoprime : Nat.Coprime q m :=
    (Nat.coprime_ordCompl (show Nat.Prime 2 by norm_num)
      (orderOf_pos g).ne').pow_left (n.factorization 2)
  (Nat.chineseRemainder hcoprime 0 1).1

private theorem twoRegularPartExponent_mod_even
    {G : Type*} [Group G] [Finite G] (g : G) :
    twoRegularPartExponent g ≡ 0 [MOD ordProj[2] (orderOf g)] := by
  exact (Nat.chineseRemainder
    ((Nat.coprime_ordCompl (show Nat.Prime 2 by norm_num)
      (orderOf_pos g).ne').pow_left ((orderOf g).factorization 2)) 0 1).2.1

private theorem twoRegularPartExponent_mod_odd
    {G : Type*} [Group G] [Finite G] (g : G) :
    twoRegularPartExponent g ≡ 1 [MOD ordCompl[2] (orderOf g)] := by
  exact (Nat.chineseRemainder
    ((Nat.coprime_ordCompl (show Nat.Prime 2 by norm_num)
      (orderOf_pos g).ne').pow_left ((orderOf g).factorization 2)) 0 1).2.2

private noncomputable def twoRegularPart
    {G : Type*} [Group G] [Finite G] (g : G) : TwoRegularElements G := by
  refine ⟨g ^ twoRegularPartExponent g, ?_⟩
  rw [IsTwoRegular]
  let q := ordProj[2] (orderOf g)
  let m := ordCompl[2] (orderOf g)
  have hmOdd : Odd m :=
    (Nat.coprime_ordCompl (show Nat.Prime 2 by norm_num)
      (orderOf_pos g).ne').odd_of_left
  have hqDvd : q ∣ twoRegularPartExponent g :=
    Nat.modEq_zero_iff_dvd.mp (twoRegularPartExponent_mod_even g)
  obtain ⟨s, hs⟩ := hqDvd
  have horder : orderOf (g ^ q) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul]
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact pow_orderOf_eq_one g
  apply Odd.of_dvd_nat hmOdd
  rw [hs, pow_mul]
  exact (orderOf_pow_dvd s).trans horder

private theorem twoRegularPart_pow_even
    {G : Type*} [Group G] [Finite G] (g : G) :
    ((twoRegularPart g : G) ^ ordProj[2] (orderOf g)) =
      g ^ ordProj[2] (orderOf g) := by
  let q := ordProj[2] (orderOf g)
  let m := ordCompl[2] (orderOf g)
  have horder : orderOf (g ^ q) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul]
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact pow_orderOf_eq_one g
  change (g ^ twoRegularPartExponent g) ^ q = g ^ q
  rw [pow_right_comm]
  exact (by
    simpa only [pow_one] using
      (pow_eq_pow_iff_modEq.mpr
        ((twoRegularPartExponent_mod_odd g).of_dvd horder) :
          (g ^ q) ^ twoRegularPartExponent g = (g ^ q) ^ 1))

private theorem matrix_trace_twoRegularPart
    {G n : Type*} [Group G] [Finite G] [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n BrauerField) (g : G) :
    Matrix.trace (ρ (twoRegularPart g : G)) = Matrix.trace (ρ g) := by
  let a := (orderOf g).factorization 2
  let q := 2 ^ a
  have hpow : (twoRegularPart g : G) ^ q = g ^ q :=
    twoRegularPart_pow_even g
  have htracePow :
      Matrix.trace (ρ (twoRegularPart g : G)) ^ q =
        Matrix.trace (ρ g) ^ q := by
    calc
      Matrix.trace (ρ (twoRegularPart g : G)) ^ q =
          Matrix.trace ((ρ (twoRegularPart g : G)) ^ q) :=
        (matrix_trace_two_pow_eq_trace_pow _ a).symm
      _ = Matrix.trace (ρ ((twoRegularPart g : G) ^ q)) := by
        exact congrArg Matrix.trace
          (map_pow ρ (twoRegularPart g : G) q).symm
      _ = Matrix.trace (ρ (g ^ q)) := by rw [hpow]
      _ = Matrix.trace ((ρ g) ^ q) := by
        exact congrArg Matrix.trace (map_pow ρ g q)
      _ = Matrix.trace (ρ g) ^ q :=
        matrix_trace_two_pow_eq_trace_pow _ a
  have hinjFrob : Function.Injective (frobenius BrauerField 2) :=
    (PerfectRing.bijective_frobenius (R := BrauerField) (p := 2)).1
  apply hinjFrob.iterate a
  simpa only [iterate_frobenius, q] using htracePow
private noncomputable def semisimpleComponentRepresentation
    (G : Type*) [Group G] [Finite G]
    (c : isotypicComponents (ModularSemisimpleQuotient G)
      (ModularSemisimpleQuotient G)) :
    G →* Matrix (Fin (componentMatrixSize G c))
      (Fin (componentMatrixSize G c)) BrauerField :=
  (Pi.evalMonoidHom
    (fun c => Matrix (Fin (componentMatrixSize G c))
      (Fin (componentMatrixSize G c)) BrauerField) c).comp
  ((componentMatrixEquiv G).toRingEquiv.toMonoidHom.comp
  ((Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))).toMonoidHom.comp
    (MonoidAlgebra.of BrauerField G)))

private theorem semisimpleComponentRepresentation_trace_conj
    (G : Type*) [Group G] [Finite G]
    (c : isotypicComponents (ModularSemisimpleQuotient G)
      (ModularSemisimpleQuotient G))
    (x y : G) (hxy : IsConj x y) :
    Matrix.trace (semisimpleComponentRepresentation G c x) =
      Matrix.trace (semisimpleComponentRepresentation G c y) := by
  obtain ⟨a, ha⟩ := isConj_iff.mp hxy
  rw [← ha]
  simp only [map_mul]
  symm
  calc
    Matrix.trace (semisimpleComponentRepresentation G c a *
        semisimpleComponentRepresentation G c x *
        semisimpleComponentRepresentation G c a⁻¹) =
      Matrix.trace (semisimpleComponentRepresentation G c a *
        (semisimpleComponentRepresentation G c x *
          semisimpleComponentRepresentation G c a⁻¹)) := by rw [mul_assoc]
    _ = Matrix.trace ((semisimpleComponentRepresentation G c x *
        semisimpleComponentRepresentation G c a⁻¹) *
        semisimpleComponentRepresentation G c a) := by
      rw [Matrix.trace_mul_comm]
    _ = Matrix.trace (semisimpleComponentRepresentation G c x) := by
      rw [mul_assoc, ← map_mul]; simp

private noncomputable def semisimpleComponentRegularTrace
    (G : Type*) [Group G] [Finite G]
    (c : isotypicComponents (ModularSemisimpleQuotient G)
      (ModularSemisimpleQuotient G)) :
    TwoRegularConjClasses G → BrauerField :=
  Quotient.lift
    (fun g : TwoRegularElements G =>
      Matrix.trace (semisimpleComponentRepresentation G c (g : G)))
    (fun x y hxy => semisimpleComponentRepresentation_trace_conj
      G c x y hxy)
private theorem semisimpleComponentRegularTrace_linearIndependent
    (G : Type*) [Group G] [Finite G] :
    LinearIndependent BrauerField (semisimpleComponentRegularTrace G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hregular c
  have hfull :
      (∑ i, coeff i • semisimpleComponentTrace G i) = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    let L : ModularSemisimpleQuotient G →ₗ[BrauerField] BrauerField :=
      ∑ i, coeff i • semisimpleComponentTrace G i
    change L (Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G)) a) = 0
    induction a using MonoidAlgebra.induction_on with
    | of g =>
        have hreg := congrFun hregular
          (Quotient.mk (twoRegularIsConjSetoid G) (twoRegularPart g))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply, semisimpleComponentRegularTrace,
          Quotient.lift_mk] at hreg
        simp_rw [matrix_trace_twoRegularPart] at hreg
        simp only [L, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, semisimpleComponentTrace, LinearMap.comp_apply]
        exact hreg
    | add x y hx hy =>
        rw [map_add, map_add, hx, hy, add_zero]
    | smul r x hx =>
        change L ((Ideal.Quotient.mkₐ BrauerField
          (Ring.jacobson (ModularGroupAlgebra G))) (r • x)) = 0
        rw [map_smul, map_smul]
        have hx' : L ((Ideal.Quotient.mkₐ BrauerField
            (Ring.jacobson (ModularGroupAlgebra G))) x) = 0 := by
          exact hx
        rw [hx', smul_zero]
  exact (Fintype.linearIndependent_iff.mp
    (semisimpleComponentTrace_linearIndependent G) coeff hfull c)
theorem card_semisimple_components_le_card_twoRegularConjClasses
    (G : Type*) [Group G] [Finite G] :
    Fintype.card (isotypicComponents
      (ModularSemisimpleQuotient G) (ModularSemisimpleQuotient G)) ≤
      Fintype.card (TwoRegularConjClasses G) := by
  classical
  calc
    Fintype.card (isotypicComponents
        (ModularSemisimpleQuotient G) (ModularSemisimpleQuotient G)) ≤
      Module.finrank BrauerField (TwoRegularConjClasses G → BrauerField) :=
        (semisimpleComponentRegularTrace_linearIndependent G).fintype_card_le_finrank
    _ = Fintype.card (TwoRegularConjClasses G) :=
      Module.finrank_fintype_fun_eq_card BrauerField

end Submission
