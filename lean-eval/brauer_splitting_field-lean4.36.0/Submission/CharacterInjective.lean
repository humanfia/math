import Submission.DescentCancellation

namespace Submission.Helpers

open scoped MonoidAlgebra

noncomputable section

section CharacterDecomposition

variable {G : Type*} [Group G]

/-- The character of a product representation is the sum of the characters. -/
lemma Representation.character_prod
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W) :
    (rho.prod sigma).character = rho.character + sigma.character := by
  funext g
  exact LinearMap.trace_prodMap' (rho g) (sigma g)

/-- An invariant direct-sum decomposition gives an equivalence of
representations. -/
noncomputable def Subrepresentation.prodEquivOfIsCompl
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {rho : Representation ℂ G V} (S T : Subrepresentation rho)
    (h : IsCompl S T) :
    (S.toRepresentation.prod T.toRepresentation).Equiv rho := by
  have hsub : IsCompl S.toSubmodule T.toSubmodule := by
    constructor
    · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf]
      change (S ⊓ T).toSubmodule = (⊥ : Subrepresentation rho).toSubmodule
      exact congrArg Subrepresentation.toSubmodule h.disjoint.eq_bot
    · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup]
      change (S ⊔ T).toSubmodule = (⊤ : Subrepresentation rho).toSubmodule
      exact congrArg Subrepresentation.toSubmodule h.codisjoint.eq_top
  refine Representation.Equiv.mk
    (S.toSubmodule.prodEquivOfIsCompl T.toSubmodule hsub) ?_
  intro g
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change rho g (x : V) + rho g (y : V) = rho g ((x : V) + (y : V))
  rw [map_add]

lemma Subrepresentation.character_add_character_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {rho : Representation ℂ G V} (S T : Subrepresentation rho)
    (h : IsCompl S T) :
    S.toRepresentation.character + T.toRepresentation.character =
      rho.character := by
  rw [← Representation.character_prod]
  exact Representation.char_iso
    (Subrepresentation.prodEquivOfIsCompl S T h)

lemma Subrepresentation.finrank_add_finrank_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {rho : Representation ℂ G V} (S T : Subrepresentation rho)
    (h : IsCompl S T) :
    Module.finrank ℂ S.toSubmodule + Module.finrank ℂ T.toSubmodule =
      Module.finrank ℂ V := by
  have he :=
    (Subrepresentation.prodEquivOfIsCompl S T h).toLinearEquiv.finrank_eq
  simpa [Module.finrank_prod] using he

/-- An injective intertwiner identifies its source representation with its
invariant range. -/
noncomputable def Representation.IntertwiningMap.equivRange
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {rho : Representation ℂ G V} {sigma : Representation ℂ G W}
    (f : Representation.IntertwiningMap rho sigma)
    (hf : Function.Injective f) :
    rho.Equiv f.range.toRepresentation := by
  refine Representation.Equiv.mk (LinearEquiv.ofInjective f.toLinearMap hf) ?_
  intro g
  ext v
  change f.toLinearMap (rho g v) = sigma g (f.toLinearMap v)
  simpa only [LinearMap.comp_apply] using
    congrArg (fun F => F v) (f.isIntertwining' g)

end CharacterDecomposition

section CharacterInjectivity

variable {G V W : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- For finite-dimensional complex representations of a finite group,
equality of characters determines the representation up to equivalence. -/
theorem nonempty_equiv_of_character_eq
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (hchar : rho.character = sigma.character) :
    Nonempty (rho.Equiv sigma) := by
  classical
  induction hVdim : Module.finrank ℂ V using Nat.strong_induction_on
      generalizing V W with
  | ind n ih =>
      by_cases hn : n = 0
      · have hVzero : Module.finrank ℂ V = 0 := hVdim.trans hn
        have hdimComplex :
            (Module.finrank ℂ V : ℂ) = Module.finrank ℂ W := by
          simpa only [Representation.char_one] using congrFun hchar 1
        have hdim : Module.finrank ℂ V = Module.finrank ℂ W := by
          exact_mod_cast hdimComplex
        have hWzero : Module.finrank ℂ W = 0 := hdim ▸ hVzero
        letI : Subsingleton V := Module.finrank_zero_iff.mp hVzero
        letI : Subsingleton W := Module.finrank_zero_iff.mp hWzero
        refine ⟨Representation.Equiv.mk
          (LinearEquiv.ofSubsingleton V W) ?_⟩
        intro g
        apply LinearMap.ext
        intro v
        exact Subsingleton.elim _ _
      · have hVpos : 0 < Module.finrank ℂ V := by
          rw [hVdim]
          omega
        letI : Nontrivial V := Module.finrank_pos_iff.mp hVpos
        letI : NeZero (Nat.card G : ℂ) :=
          ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
        letI : rho.IsSemisimpleRepresentation := by infer_instance
        letI : sigma.IsSemisimpleRepresentation := by infer_instance
        letI : IsSemisimpleModule ℂ[G] rho.asModule :=
          (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
            rho).mp inferInstance
        letI : Nontrivial rho.asModule :=
          rho.asModuleEquiv.toEquiv.nontrivial
        obtain ⟨S, hS⟩ :=
          IsSemisimpleModule.exists_simple_submodule ℂ[G] rho.asModule
        letI : IsSimpleModule ℂ[G] S := hS
        let eta : Representation ℂ G S := Representation.ofModule' S
        letI : eta.IsIrreducible := by
          rw [Representation.irreducible_iff_isSimpleModule_asModule]
          let e : eta.asModule ≃ₗ[ℂ[G]] S :=
            { toFun := eta.asModuleEquiv
              invFun := eta.asModuleEquiv.symm
              left_inv := eta.asModuleEquiv.symm_apply_apply
              right_inv := eta.asModuleEquiv.apply_symm_apply
              map_add' := eta.asModuleEquiv.map_add
              map_smul' := by
                intro r x
                rw [eta.asModuleEquiv_map_smul]
                change eta.asAlgebraHom r (eta.asModuleEquiv x) =
                  r • eta.asModuleEquiv x
                simp [eta, Representation.asAlgebraHom,
                  Representation.ofModule'] }
          exact IsSimpleModule.congr e
        letI : Nontrivial S := IsSimpleModule.nontrivial ℂ[G] S
        let incl : Representation.IntertwiningMap eta rho :=
          { toLinearMap :=
              rho.asModuleEquiv.toLinearMap.comp
                (S.subtype.restrictScalars ℂ)
            isIntertwining' g := by
              ext v
              change rho.asModuleEquiv (S.subtype (eta g v)) =
                rho g (rho.asModuleEquiv (S.subtype v))
              change rho.asModuleEquiv
                (S.subtype ((MonoidAlgebra.of ℂ G g) • v)) = _
              rw [S.subtype.map_smul, rho.asModuleEquiv_map_smul,
                Representation.asAlgebraHom_of] }
        have hincl_injective : Function.Injective incl := by
          intro x y hxy
          apply S.injective_subtype
          apply rho.asModuleEquiv.injective
          simpa [incl] using hxy
        letI : FiniteDimensional ℂ S :=
          FiniteDimensional.of_injective incl.toLinearMap hincl_injective
        have hincl : incl ≠ 0 := by
          have hlin : incl.toLinearMap ≠ 0 :=
            LinearMap.ne_zero_of_injective hincl_injective
          intro hi
          apply hlin
          simpa [incl] using
            congrArg Representation.IntertwiningMap.toLinearMap hi
        have hmRho :
            0 < Module.finrank ℂ
              (Representation.IntertwiningMap eta rho) :=
          Module.finrank_pos_iff_exists_ne_zero.mpr ⟨incl, hincl⟩
        letI : Invertible (Nat.card G : ℂ) :=
          invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        have hinnerRho :=
          Representation.card_inv_mul_sum_char_mul_char_eq_finrank eta rho
        have hinnerSigma :=
          Representation.card_inv_mul_sum_char_mul_char_eq_finrank eta sigma
        rw [hchar] at hinnerRho
        have hhomComplex :
            (Module.finrank ℂ
                (Representation.IntertwiningMap eta rho) : ℂ) =
              Module.finrank ℂ
                (Representation.IntertwiningMap eta sigma) :=
          hinnerRho.symm.trans hinnerSigma
        have hhom :
            Module.finrank ℂ (Representation.IntertwiningMap eta rho) =
              Module.finrank ℂ
                (Representation.IntertwiningMap eta sigma) := by
          exact_mod_cast hhomComplex
        have hmSigma :
            0 < Module.finrank ℂ
              (Representation.IntertwiningMap eta sigma) := by
          rwa [← hhom]
        obtain ⟨f, hf⟩ :=
          Module.finrank_pos_iff_exists_ne_zero.mp hmSigma
        have hfinj : Function.Injective f :=
          (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
        obtain ⟨RT, hRT⟩ := exists_isCompl incl.range
        obtain ⟨ST, hST⟩ := exists_isCompl f.range
        have hcharRangeRho :
            eta.character = incl.range.toRepresentation.character :=
          Representation.char_iso
            (Representation.IntertwiningMap.equivRange incl hincl_injective)
        have hcharRangeSigma :
            eta.character = f.range.toRepresentation.character :=
          Representation.char_iso
            (Representation.IntertwiningMap.equivRange f hfinj)
        have hcharRho :
            incl.range.toRepresentation.character +
                RT.toRepresentation.character =
              rho.character :=
          Subrepresentation.character_add_character_eq incl.range RT hRT
        have hcharSigma :
            f.range.toRepresentation.character +
                ST.toRepresentation.character =
              sigma.character :=
          Subrepresentation.character_add_character_eq f.range ST hST
        have hcharCompl :
            RT.toRepresentation.character =
              ST.toRepresentation.character := by
          funext g
          have hrangeRho := congrFun hcharRangeRho g
          have hrangeSigma := congrFun hcharRangeSigma g
          have hrho :
              incl.range.toRepresentation.character g +
                  RT.toRepresentation.character g =
                rho.character g := by
            simpa only [Pi.add_apply] using congrFun hcharRho g
          have hsigma :
              f.range.toRepresentation.character g +
                  ST.toRepresentation.character g =
                sigma.character g := by
            simpa only [Pi.add_apply] using congrFun hcharSigma g
          have hcharacters := congrFun hchar g
          rw [← hrho, ← hsigma, ← hrangeRho, ← hrangeSigma] at hcharacters
          exact add_left_cancel hcharacters
        have hdimRange :
            Module.finrank ℂ S =
              Module.finrank ℂ incl.range.toSubmodule :=
          (Representation.IntertwiningMap.equivRange incl
            hincl_injective).toLinearEquiv.finrank_eq
        have hdimRho :
            Module.finrank ℂ incl.range.toSubmodule +
                Module.finrank ℂ RT.toSubmodule =
              Module.finrank ℂ V :=
          Subrepresentation.finrank_add_finrank_eq incl.range RT hRT
        have hmeasure : Module.finrank ℂ RT.toSubmodule < n := by
          have hSpos : 0 < Module.finrank ℂ S :=
            Module.finrank_pos_iff.mpr inferInstance
          omega
        obtain ⟨eCompl⟩ :=
          ih (Module.finrank ℂ RT.toSubmodule) hmeasure
            RT.toRepresentation ST.toRepresentation hcharCompl rfl
        let eRange :
            incl.range.toRepresentation.Equiv
              f.range.toRepresentation :=
          (Representation.IntertwiningMap.equivRange incl
            hincl_injective).symm.trans
              (Representation.IntertwiningMap.equivRange f hfinj)
        let eProd :
            (incl.range.toRepresentation.prod RT.toRepresentation).Equiv
              (f.range.toRepresentation.prod ST.toRepresentation) :=
          prodRepresentationEquiv eRange eCompl
        exact ⟨(Subrepresentation.prodEquivOfIsCompl incl.range RT hRT).symm
          |>.trans eProd
          |>.trans (Subrepresentation.prodEquivOfIsCompl f.range ST hST)⟩

end CharacterInjectivity

section CharacterStableDescent

variable {K G V U T : Type}
variable [Field K] [CharZero K]
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
variable [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

/-- A character-level stable relation suffices for cancellation descent. -/
theorem Descends.of_character_stable
    (fieldMap : K →+* ℂ)
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (tau : Representation ℂ G U) (upsilon : Representation ℂ G T)
    (hchar : (rho.prod tau).character = upsilon.character)
    (htau : Descends fieldMap tau)
    (hupsilon : Descends fieldMap upsilon) :
    Descends fieldMap rho := by
  obtain ⟨e⟩ := nonempty_equiv_of_character_eq (rho.prod tau) upsilon hchar
  exact Descends.of_stable_equiv fieldMap rho tau upsilon e htau hupsilon

end CharacterStableDescent

end

end Submission.Helpers
