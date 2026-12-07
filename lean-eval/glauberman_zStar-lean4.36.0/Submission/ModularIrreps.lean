import Submission.BrauerCharacters
import Submission.BrauerSuzukiExt.FeitThompson.Representation.SimpleCriteria
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.FiniteLength

set_option linter.style.haveILetI false

namespace Submission

open CategoryTheory

universe u v

def SimpleFDRep (K : Type*) [Field K] (G : Type*) [Group G] :=
  {V : FDRep K G // CategoryTheory.Simple V}

def simpleFDRepIso {K : Type*} [Field K] {G : Type*} [Group G]
    (V W : SimpleFDRep K G) : Prop :=
  Nonempty (V.1 ≅ W.1)

theorem simpleFDRepIso_equivalence (K : Type*) [Field K]
    (G : Type*) [Group G] :
    Equivalence (fun V W : SimpleFDRep K G => simpleFDRepIso V W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V
    exact ⟨Iso.refl V.1⟩
  · intro V W h
    exact ⟨h.some.symm⟩
  · intro U V W hUV hVW
    exact ⟨hUV.some.trans hVW.some⟩

def simpleFDRepIsoSetoid (K : Type*) [Field K]
    (G : Type*) [Group G] : Setoid (SimpleFDRep K G) :=
  ⟨simpleFDRepIso, simpleFDRepIso_equivalence K G⟩

def IrrepIndex (K : Type*) [Field K] (G : Type*) [Group G] :=
  Quotient (simpleFDRepIsoSetoid K G)

noncomputable def IrrepIndex.rep {K : Type*} [Field K]
    {G : Type*} [Group G] (χ : IrrepIndex K G) : FDRep K G :=
  (Quotient.out χ).1

theorem IrrepIndex.rep_simple {K : Type*} [Field K]
    {G : Type*} [Group G] (χ : IrrepIndex K G) :
    CategoryTheory.Simple χ.rep :=
  (Quotient.out χ).2

theorem IrrepIndex.mk_rep {K : Type*} [Field K]
    {G : Type*} [Group G] (χ : IrrepIndex K G) :
    Quotient.mk (simpleFDRepIsoSetoid K G)
      (⟨χ.rep, IrrepIndex.rep_simple χ⟩ : SimpleFDRep K G) = χ :=
  Quotient.out_eq χ

noncomputable def IrrepIndex.mk {K : Type*} [Field K]
    {G : Type*} [Group G] (V : SimpleFDRep K G) : IrrepIndex K G :=
  Quotient.mk (simpleFDRepIsoSetoid K G) V

theorem IrrepIndex.rep_mk_iso {K : Type*} [Field K]
    {G : Type*} [Group G] (V : SimpleFDRep K G) :
    Nonempty ((IrrepIndex.mk V).rep ≅ V.1) := by
  change simpleFDRepIso
    (⟨(IrrepIndex.mk V).rep, IrrepIndex.rep_simple (IrrepIndex.mk V)⟩ :
      SimpleFDRep K G) V
  have hrel :
      (simpleFDRepIsoSetoid K G).r
        (⟨(IrrepIndex.mk V).rep, IrrepIndex.rep_simple (IrrepIndex.mk V)⟩ :
          SimpleFDRep K G) V := by
    apply Quotient.exact
    simpa only [IrrepIndex.mk] using IrrepIndex.mk_rep (IrrepIndex.mk V)
  exact hrel

theorem IrrepIndex.eq_of_rep_asModule_linearEquiv
    {K : Type*} [Field K] {G : Type*} [Group G]
    {χ ψ : IrrepIndex K G}
    (e : let F := forget₂ (FDRep K G) (Rep K G)
      (F.obj χ.rep).ρ.asModule ≃ₗ[MonoidAlgebra K G]
        (F.obj ψ.rep).ρ.asModule) : χ = ψ := by
  let F := forget₂ (FDRep K G) (Rep K G)
  let Vχ := F.obj χ.rep
  let Vψ := F.obj ψ.rep
  let iRep : Vχ ≅ Vψ :=
    (Rep.unitIso Vχ).trans
      (((Rep.ofModuleMonoidAlgebra (k := K) (G := G)).mapIso e.toModuleIso).trans
        (Rep.unitIso Vψ).symm)
  let iFD : χ.rep ≅ ψ.rep := F.preimageIso iRep
  rw [← IrrepIndex.mk_rep χ, ← IrrepIndex.mk_rep ψ]
  apply Quotient.sound
  exact ⟨iFD⟩

private theorem exists_regularCompositionSeries (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G] :
    ∃ s : CompositionSeries
        (Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)),
      s.head = ⊥ ∧ s.last = ⊤ := by
  letI : IsNoetherian (MonoidAlgebra K G) (MonoidAlgebra K G) :=
    isNoetherian_of_tower K inferInstance
  letI : IsArtinian (MonoidAlgebra K G) (MonoidAlgebra K G) :=
    isArtinian_of_tower K inferInstance
  exact exists_compositionSeries_of_isNoetherian_isArtinian _ _

private noncomputable def regularCompositionSeries (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G] :
    CompositionSeries (Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)) :=
  Classical.choose (exists_regularCompositionSeries K G)

@[simp]
private theorem regularCompositionSeries_head (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G] :
    (regularCompositionSeries K G).head = ⊥ :=
  (Classical.choose_spec (exists_regularCompositionSeries K G)).1

@[simp]
private theorem regularCompositionSeries_last (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G] :
    (regularCompositionSeries K G).last = ⊤ :=
  (Classical.choose_spec (exists_regularCompositionSeries K G)).2

private abbrev regularFactorModule (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G]
    (i : Fin (regularCompositionSeries K G).length) :=
  let s := regularCompositionSeries K G
  (s i.succ : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)) ⧸
    (s i.castSucc).comap (s i.succ).subtype

private def regularFactorRepresents (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G]
    (i : Fin (regularCompositionSeries K G).length)
    (χ : IrrepIndex K G) : Prop :=
  let V := (forget₂ (FDRep K G) (Rep K G)).obj χ.rep
  Nonempty (regularFactorModule K G i ≃ₗ[MonoidAlgebra K G] V.ρ.asModule)

private theorem IrrepIndex.rep_isSimpleModule {K : Type*} [Field K]
    {G : Type*} [Group G] (χ : IrrepIndex K G) :
    let V := (forget₂ (FDRep K G) (Rep K G)).obj χ.rep
    IsSimpleModule (MonoidAlgebra K G) V.ρ.asModule := by
  let F := forget₂ (FDRep K G) (Rep K G)
  let V := F.obj χ.rep
  letI : CategoryTheory.Simple χ.rep := IrrepIndex.rep_simple χ
  have hnontrivial : Nontrivial V.ρ.asModule := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    letI : Subsingleton V.ρ.asModule := hsub
    letI : Subsingleton V := V.ρ.asModuleEquiv.toEquiv.symm.subsingleton
    apply CategoryTheory.Simple.not_isZero χ.rep
    apply CategoryTheory.Limits.IsZero.of_full_of_faithful_of_isZero F
    rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
    ext x
    exact Subsingleton.elim _ _
  letI : Nontrivial V.ρ.asModule := hnontrivial
  rw [isSimpleModule_iff]
  apply IsSimpleOrder.of_forall_eq_top
  intro N hN
  let σ := Subrepresentation.ofSubmodule' N
  letI : Module.Finite K V := by
    change Module.Finite K χ.rep
    infer_instance
  let W : FDRep K G := FDRep.of σ.toRepresentation
  let iRep : F.obj W ⟶ V := by
    change Rep.of σ.toRepresentation ⟶ V
    exact Rep.ofHom
      { toLinearMap := σ.toSubmodule.subtype
        isIntertwining' := by
          intro g
          ext x
          rfl }
  let iFD : W ⟶ χ.rep := F.preimage iRep
  haveI : CategoryTheory.Mono iRep :=
    (Rep.mono_iff_injective iRep).2 σ.toSubmodule.injective_subtype
  haveI : CategoryTheory.Mono iFD :=
    F.mono_of_mono_map (by
      rw [F.map_preimage iRep]
      infer_instance)
  have hiRep : iRep ≠ 0 := by
    intro hi
    obtain ⟨x, hxN, hx0⟩ := N.ne_bot_iff.mp hN
    have hx := CategoryTheory.ConcreteCategory.congr_hom hi
      (⟨x, hxN⟩ : σ.toSubmodule)
    apply hx0
    calc
      x = V.ρ.asModuleEquiv.symm (V.ρ.asModuleEquiv x) :=
        (V.ρ.asModuleEquiv.symm_apply_apply x).symm
      _ = V.ρ.asModuleEquiv.symm
          (CategoryTheory.ConcreteCategory.hom iRep ⟨x, hxN⟩) := by
        rfl
      _ = V.ρ.asModuleEquiv.symm 0 := congrArg V.ρ.asModuleEquiv.symm hx
      _ = 0 := map_zero V.ρ.asModuleEquiv.symm
  have hiFD : iFD ≠ 0 := by
    intro hi
    apply hiRep
    rw [← F.map_preimage iRep]
    have hi' : F.preimage iRep = 0 := by simpa [iFD] using hi
    rw [hi']
    simp
  haveI : CategoryTheory.IsIso iFD :=
    (CategoryTheory.Simple.mono_isIso_iff_nonzero iFD).2 hiFD
  haveI : CategoryTheory.IsIso iRep := by
    rw [← F.map_preimage iRep]
    infer_instance
  have hsurjective : Function.Surjective
      (CategoryTheory.ConcreteCategory.hom iRep) :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso iRep).2
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ := hsurjective (V.ρ.asModuleEquiv x)
  change V.ρ.asModuleEquiv x ∈ σ.toSubmodule
  rw [← hy]
  exact y.property

private theorem regularFactorRepresents_unique {K : Type*} [Field K]
    {G : Type*} [Group G] [Finite G]
    {i : Fin (regularCompositionSeries K G).length}
    {χ ψ : IrrepIndex K G}
    (hχ : regularFactorRepresents K G i χ)
    (hψ : regularFactorRepresents K G i ψ) : χ = ψ := by
  let F := forget₂ (FDRep K G) (Rep K G)
  let Vχ := F.obj χ.rep
  let Vψ := F.obj ψ.rep
  let e : Vχ.ρ.asModule ≃ₗ[MonoidAlgebra K G] Vψ.ρ.asModule :=
    hχ.some.symm.trans hψ.some
  let iRep : Vχ ≅ Vψ :=
    (Rep.unitIso Vχ).trans
      (((Rep.ofModuleMonoidAlgebra (k := K) (G := G)).mapIso e.toModuleIso).trans
        (Rep.unitIso Vψ).symm)
  let iFD : χ.rep ≅ ψ.rep := F.preimageIso iRep
  rw [← IrrepIndex.mk_rep χ, ← IrrepIndex.mk_rep ψ]
  apply Quotient.sound
  exact ⟨iFD⟩

private noncomputable def regularFactorIndex (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G]
    (i : Fin (regularCompositionSeries K G).length) :
    Option (IrrepIndex K G) := by
  classical
  exact if h : ∃ χ, regularFactorRepresents K G i χ then
      some (Classical.choose h)
    else
      none

private theorem regularFactorIndex_eq_some {K : Type*} [Field K]
    {G : Type*} [Group G] [Finite G]
    {i : Fin (regularCompositionSeries K G).length}
    {χ : IrrepIndex K G} (hχ : regularFactorRepresents K G i χ) :
    regularFactorIndex K G i = some χ := by
  unfold regularFactorIndex
  split
  · rename_i h
    apply congrArg some
    exact regularFactorRepresents_unique (Classical.choose_spec h) hχ
  · rename_i h
    exact (h ⟨χ, hχ⟩).elim

private theorem exists_regularFactorRepresents {K : Type*} [Field K]
    {G : Type*} [Group G] [Finite G] (χ : IrrepIndex K G) :
    ∃ i : Fin (regularCompositionSeries K G).length,
      regularFactorRepresents K G i χ := by
  let s := regularCompositionSeries K G
  let F := forget₂ (FDRep K G) (Rep K G)
  let V := F.obj χ.rep
  letI : IsSimpleModule (MonoidAlgebra K G) V.ρ.asModule :=
    IrrepIndex.rep_isSimpleModule χ
  obtain ⟨I, hI, ⟨eχ⟩⟩ :=
    isSimpleModule_iff_quot_maximal.mp
      (show IsSimpleModule (MonoidAlgebra K G) V.ρ.asModule from inferInstance)
  have hcov : (I : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)) ⋖ s.last := by
    rw [show s.last = ⊤ from regularCompositionSeries_last K G]
    exact (Ideal.isMaximal_def.mp hI).covBy_top
  have hhead : s.head ≤ (I : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)) := by
    rw [show s.head = ⊥ from regularCompositionSeries_head K G]
    exact bot_le
  obtain ⟨u, _, _, hlast, hequiv⟩ :=
    CompositionSeries.exists_last_eq_snoc_equivalent s I hcov hhead
  have huCov : u.last ⋖ s.last := hlast.symm ▸ hcov
  let u' := RelSeries.snoc u s.last huCov
  have hequiv' : CompositionSeries.Equivalent s u' := by
    simpa [u', huCov] using hequiv
  let j : Fin u'.length := ⟨u.length, by simp [u']⟩
  let i : Fin s.length := hequiv'.choose.symm j
  have hij : hequiv'.choose i = j := hequiv'.choose.apply_symm_apply j
  have hfactor := hequiv'.choose_spec i
  rw [hij] at hfactor
  have hjlower : u' j.castSucc = I := by
    calc
      u' j.castSucc = u' (Fin.last u.length).castSucc := by
        congr 1
      _ = u (Fin.last u.length) := RelSeries.snoc_castSucc u s.last huCov _
      _ = u.last := rfl
      _ = I := hlast
  have hjupper : u' j.succ = ⊤ := by
    calc
      u' j.succ = u' (Fin.last (u.length + 1)) := by
        congr 1
      _ = s.last := RelSeries.last_snoc' u s.last huCov
      _ = ⊤ := regularCompositionSeries_last K G
  rw [hjlower, hjupper] at hfactor
  let topQuotEquiv :
      ((⊤ : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)) ⧸
          Submodule.comap
            (Submodule.subtype
              (⊤ : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)))
            (I : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G))) ≃ₗ[MonoidAlgebra K G]
        (MonoidAlgebra K G) ⧸ I := by
    apply Submodule.Quotient.equiv _ _
      (Submodule.topEquiv :
        (⊤ : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G)) ≃ₗ[MonoidAlgebra K G]
          MonoidAlgebra K G)
    ext x
    simp
  refine ⟨i, ?_⟩
  change Nonempty
    (regularFactorModule K G i ≃ₗ[MonoidAlgebra K G] V.ρ.asModule)
  exact ⟨hfactor.linearEquiv.trans topQuotEquiv |>.trans eχ.symm⟩

noncomputable def regularSimpleFactors (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G] : Finset (IrrepIndex K G) := by
  classical
  exact Finset.univ.biUnion fun i =>
    match regularFactorIndex K G i with
    | none => ∅
    | some χ => {χ}

theorem irrepIndex_mem_regularSimpleFactors {K : Type*} [Field K]
    {G : Type*} [Group G] [Finite G] (χ : IrrepIndex K G) :
    χ ∈ regularSimpleFactors K G := by
  classical
  obtain ⟨i, hi⟩ := exists_regularFactorRepresents χ
  rw [regularSimpleFactors, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [regularFactorIndex_eq_some hi]
  simp

theorem exists_fin_surjective_irrepIndex (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G] :
    ∃ n : ℕ, ∃ f : Fin n → IrrepIndex K G, Function.Surjective f := by
  classical
  cases isEmpty_or_nonempty (IrrepIndex K G) with
  | inl hempty =>
      letI : IsEmpty (IrrepIndex K G) := hempty
      exact ⟨0, Fin.elim0, fun χ => isEmptyElim χ⟩
  | inr hnonempty =>
      letI : Nonempty (IrrepIndex K G) := hnonempty
      let s := regularSimpleFactors K G
      let e := s.equivFin
      refine ⟨s.card, fun i => (e.symm i).1, ?_⟩
      intro χ
      refine ⟨e ⟨χ, irrepIndex_mem_regularSimpleFactors χ⟩, ?_⟩
      simp [e]

noncomputable instance IrrepIndex.instFintype (K : Type*) [Field K]
    (G : Type*) [Group G] [Finite G] : Fintype (IrrepIndex K G) := by
  classical
  let h := exists_fin_surjective_irrepIndex K G
  let n := Classical.choose h
  let f := Classical.choose (Classical.choose_spec h)
  have hf : Function.Surjective f := Classical.choose_spec (Classical.choose_spec h)
  exact Fintype.ofSurjective f hf

abbrev BrauerIrrep (G : Type*) [Group G] := IrrepIndex BrauerField G

noncomputable def BrauerIrrep.rep {G : Type*} [Group G]
    (φ : BrauerIrrep G) : FDRep BrauerField G :=
  IrrepIndex.rep φ

theorem BrauerIrrep.rep_simple {G : Type*} [Group G]
    (φ : BrauerIrrep G) : CategoryTheory.Simple φ.rep :=
  IrrepIndex.rep_simple φ

noncomputable def BrauerIrrep.character {G : Type*} [Group G]
    (φ : BrauerIrrep G) : TwoRegularElements G → ℂ :=
  brauerCharacter φ.rep

theorem IrrepIndex.rep_isIrreducible {K : Type*} [Field K]
    {G : Type*} [Group G] (χ : IrrepIndex K G) :
    Representation.IsIrreducible (FDRep.ρ χ.rep) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact IrrepIndex.rep_isSimpleModule χ

theorem simple_fdRep_of_isIrreducible
    {K V : Type u} [Field K] {G : Type v} [Group G]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : Representation K G V) (hρ : Representation.IsIrreducible ρ) :
    CategoryTheory.Simple (FDRep.of ρ) := by
  let A := MonoidAlgebra K G
  haveI : IsSimpleModule A ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  let R := Rep.of ρ
  haveI : IsSimpleModule A (Rep.toModuleMonoidAlgebra.obj R) := by
    change IsSimpleModule A ρ.asModule
    infer_instance
  haveI : CategoryTheory.Simple (Rep.toModuleMonoidAlgebra.obj R) :=
    simple_of_isSimpleModule
  haveI : CategoryTheory.Simple
      ((Rep.toModuleMonoidAlgebra ⋙
        Rep.ofModuleMonoidAlgebra (k := K) (G := G)).obj R) :=
    CategoryTheory.simple_obj (Rep.ofModuleMonoidAlgebra (k := K) (G := G))
      (Rep.toModuleMonoidAlgebra.obj R)
  haveI : CategoryTheory.Simple R :=
    CategoryTheory.Simple.of_iso (Rep.unitIso R)
  let F := forget₂ (FDRep K G) (Rep K G)
  haveI : CategoryTheory.Simple (F.obj (FDRep.of ρ)) := by
    change CategoryTheory.Simple R
    infer_instance
  exact F.simple_of_simple_obj (FDRep.of ρ)

abbrev OrdinaryIrrep (G : Type*) [Group G] := IrrepIndex ℂ G

noncomputable def OrdinaryIrrep.rep {G : Type*} [Group G]
    (χ : OrdinaryIrrep G) : FDRep ℂ G :=
  IrrepIndex.rep χ

theorem OrdinaryIrrep.rep_simple {G : Type*} [Group G]
    (χ : OrdinaryIrrep G) : CategoryTheory.Simple χ.rep :=
  IrrepIndex.rep_simple χ

noncomputable def OrdinaryIrrep.character {G : Type*} [Group G]
    (χ : OrdinaryIrrep G) : G → ℂ :=
  FDRep.character χ.rep

noncomputable def OrdinaryIrrep.degree {G : Type*} [Group G]
    (χ : OrdinaryIrrep G) : ℂ :=
  χ.character 1

noncomputable def trivialSimpleFDRep
    (G : Type*) [Group G] : SimpleFDRep ℂ G := by
  let ρ := Representation.trivial ℂ G ℂ
  have hρ : Representation.IsIrreducible ρ := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
    exact is_simple_module_of_finrank_eq_one
      (K := ℂ) (A := MonoidAlgebra ℂ G) (V := ρ.asModule)
      (CommSemiring.finrank_self ℂ)
  letI : CategoryTheory.Simple (FDRep.of ρ) :=
    simple_fdRep_of_isIrreducible ρ hρ
  exact ⟨FDRep.of ρ, inferInstance⟩

noncomputable def trivialOrdinaryIrrep
    (G : Type*) [Group G] : OrdinaryIrrep G :=
  IrrepIndex.mk (trivialSimpleFDRep G)

theorem trivialOrdinaryIrrep_rep_iso
    (G : Type*) [Group G] :
    Nonempty ((trivialOrdinaryIrrep G).rep ≅
      FDRep.of (Representation.trivial ℂ G ℂ)) := by
  exact IrrepIndex.rep_mk_iso (trivialSimpleFDRep G)

end Submission
