import Submission.LachlanFinalGraph

namespace Submission.ModelTheory

open Cardinal FirstOrder FirstOrder.Language

noncomputable section

variable {L : Language.{0, 0}} {T : L.Theory}

namespace AtomicBase

def reductConstantsEmbedding {source target : Type} {constants : Type}
    [L[[constants]].Structure source] [L[[constants]].Structure target]
    (embedding : source ↪ₑ[L[[constants]]] target) :
    letI : L.Structure source := (L.lhomWithConstants constants).reduct source
    letI : L.Structure target := (L.lhomWithConstants constants).reduct target
    source ↪ₑ[L] target := by
  letI : L.Structure source := (L.lhomWithConstants constants).reduct source
  letI : L.Structure target := (L.lhomWithConstants constants).reduct target
  exact {
    toFun := embedding
    map_formula' := by
      intro arity formula tuple
      rw [← (L.lhomWithConstants constants).realize_onFormula formula,
        ← (L.lhomWithConstants constants).realize_onFormula formula]
      exact embedding.map_formula _ _
  }

noncomputable def countableSubmodel (hL : L.card ≤ ℵ₀) (hSat : T.IsSatisfiable)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model) :
    L.ElementarySubstructure hSat.some := by
  let ambient := hSat.some
  letI : Infinite ambient := hInf ambient
  let existence := exists_elementarySubstructure_card_eq
    (L := L) (M := ambient) (∅ : Set ambient) (ℵ₀ : Cardinal.{0}) le_rfl
    (by simp) (by simpa only [Cardinal.lift_id] using hL)
    (by simpa only [Cardinal.lift_id] using aleph0_le_mk ambient)
  exact Classical.choose existence

theorem countableSubmodel_card (hL : L.card ≤ ℵ₀) (hSat : T.IsSatisfiable)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model) :
    #(countableSubmodel hL hSat hInf) = ℵ₀ := by
  unfold countableSubmodel
  dsimp only
  letI : Infinite hSat.some := hInf hSat.some
  simpa only [Cardinal.lift_id] using
    (Classical.choose_spec (exists_elementarySubstructure_card_eq
    (L := L) (M := hSat.some) (∅ : Set hSat.some) (ℵ₀ : Cardinal.{0}) le_rfl
    (by simp) (by simpa only [Cardinal.lift_id] using hL)
    (by simpa only [Cardinal.lift_id] using aleph0_le_mk hSat.some))).2

noncomputable def countableModel (hL : L.card ≤ ℵ₀) (hSat : T.IsSatisfiable)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model) :
    Theory.ModelType.{0, 0, 0} T :=
  (countableSubmodel hL hSat hInf).toModel T

theorem countableModel_card (hL : L.card ≤ ℵ₀) (hSat : T.IsSatisfiable)
    (hInf : ∀ model : Theory.ModelType.{0, 0, 0} T, Infinite model) :
    #(countableModel hL hSat hInf) = ℵ₀ := by
  change #(countableSubmodel hL hSat hInf) = ℵ₀
  exact countableSubmodel_card hL hSat hInf

abbrev EmptyParameters (model : Theory.ModelType.{0, 0, 0} T) : Set model := ∅

noncomputable def emptyParameterTarget (hT : T.IsComplete)
    (base target : Theory.ModelType.{0, 0, 0} T) :
    Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) (EmptyParameters base)) := by
  letI : (constantsOn (EmptyParameters base)).Structure target :=
    constantsOn.structure isEmptyElim
  letI : L[[(EmptyParameters base)]].Structure target :=
    @Language.sumStructure L (constantsOn (EmptyParameters base)) target
      target.struc (inferInstance : (constantsOn (EmptyParameters base)).Structure target)
  refine {
    Carrier := target
    is_model := ?_
  }
  refine ⟨?_⟩
  intro sentence hsentence
  let addEmpty := LEquiv.addEmptyConstants L (EmptyParameters base)
  letI : addEmpty.toLHom.IsExpansionOn base := by
    constructor
    · intro n function arguments
      rfl
    · intro n relation arguments
      rfl
  letI : addEmpty.toLHom.IsExpansionOn target := by
    constructor
    · intro n function arguments
      rfl
    · intro n relation arguments
      rfl
  let reductSentence : L.Sentence := addEmpty.onSentence.symm sentence
  have hbaseSentence : base ⊨ sentence := mem_completeTheory.mp hsentence
  have hbaseReduct : base ⊨ reductSentence := by
    apply (Transport.realize_onSentence addEmpty.toLHom reductSentence).mp
    rw [show addEmpty.toLHom.onSentence reductSentence = sentence from
      addEmpty.onSentence.apply_symm_apply sentence]
    exact hbaseSentence
  have htargetReduct : target ⊨ reductSentence := by
    exact (hT.realize_sentence_iff reductSentence target).2
      ((hT.realize_sentence_iff reductSentence base).1 hbaseReduct)
  rw [← show addEmpty.toLHom.onSentence reductSentence = sentence from
    addEmpty.onSentence.apply_symm_apply sentence]
  exact (Transport.realize_onSentence addEmpty.toLHom reductSentence).mpr htargetReduct

noncomputable def model (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (hSat : T.IsSatisfiable)
    (hInf : ∀ candidate : Theory.ModelType.{0, 0, 0} T, Infinite candidate) :
    Theory.ModelType.{0, 0, 0} T := by
  let base := countableModel hL hSat hInf
  let parameters : Set base := EmptyParameters base
  let source := atomicModelOver hω base parameters
  let embedding := atomicModelElementaryEmbedding hω base parameters
  letI : L.Structure source := (L.lhomWithConstants parameters).reduct source
  let reductEmbedding := reductConstantsEmbedding (L := L) embedding
  change source ↪ₑ[L] base at reductEmbedding
  exact {
    Carrier := source
    is_model := (reductEmbedding.theory_model_iff T).mpr base.is_model
  }

theorem model_card_le (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (hSat : T.IsSatisfiable)
    (hInf : ∀ candidate : Theory.ModelType.{0, 0, 0} T, Infinite candidate) :
    #(model hω hL hSat hInf) ≤ ℵ₀ := by
  let base := countableModel hL hSat hInf
  have hbase : #base = ℵ₀ := countableModel_card hL hSat hInf
  change #(atomicModelOver hω base (EmptyParameters base)) ≤ ℵ₀
  rw [atomicModelOver_carrier]
  exact (Cardinal.mk_subtype_le _).trans_eq hbase

theorem model_card (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (hSat : T.IsSatisfiable)
    (hInf : ∀ candidate : Theory.ModelType.{0, 0, 0} T, Infinite candidate) :
    #(model hω hL hSat hInf) = ℵ₀ := by
  apply le_antisymm (model_card_le hω hL hSat hInf)
  letI : Infinite (model hω hL hSat hInf) := hInf (model hω hL hSat hInf)
  exact aleph0_le_mk _

noncomputable def embedding (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (hT : T.IsComplete)
    (hInf : ∀ candidate : Theory.ModelType.{0, 0, 0} T, Infinite candidate)
    (target : Theory.ModelType.{0, 0, 0} T) :
    model hω hL hT.1 hInf ↪ₑ[L] target := by
  let base := countableModel hL hT.1 hInf
  let parameters : Set base := EmptyParameters base
  let targetModel := emptyParameterTarget hT base target
  let parameterEmbedding := hω.atomicModelOverEmbedding base parameters targetModel
  letI : L.Structure (atomicModelOver hω base parameters) :=
    (L.lhomWithConstants parameters).reduct (atomicModelOver hω base parameters)
  letI : L.Structure targetModel :=
    (L.lhomWithConstants parameters).reduct targetModel
  let reductEmbedding := reductConstantsEmbedding (L := L) parameterEmbedding
  change atomicModelOver hω base parameters ↪ₑ[L] target at reductEmbedding
  exact reductEmbedding

structure ControlledHull (N : Theory.ModelType.{0, 0, 0} T) (A : Set N) where
  submodel : L.ElementarySubstructure N
  contains : A ⊆ submodel
  card_le : #submodel ≤ max ℵ₀ #A

noncomputable def controlledHull (hL : L.card ≤ ℵ₀)
    (N : Theory.ModelType.{0, 0, 0} T) (A : Set N) : ControlledHull N A := by
  let bound := max ℵ₀ #A
  by_cases hsmall : #N ≤ bound
  · exact {
      submodel := ⊤
      contains := Set.subset_univ A
      card_le := (Cardinal.mk_subtype_le _).trans hsmall
    }
  · have hboundModel : bound ≤ #N := le_of_lt (lt_of_not_ge hsmall)
    let existence := exists_elementarySubstructure_card_eq
      (L := L) (M := N) A bound (le_max_left ℵ₀ #A)
      (by simpa only [Cardinal.lift_id] using le_max_right ℵ₀ #A)
      (by simpa only [Cardinal.lift_id] using hL.trans (le_max_left ℵ₀ #A))
      (by simpa only [Cardinal.lift_id] using hboundModel)
    let submodel := Classical.choose existence
    have hcontains := (Classical.choose_spec existence).1
    have hcard := (Classical.choose_spec existence).2
    exact {
      submodel := submodel
      contains := hcontains
      card_le := by
        change #submodel ≤ bound
        simpa only [submodel, Cardinal.lift_id] using hcard.le
    }

abbrev ControlledHull.parameters {N : Theory.ModelType.{0, 0, 0} T} {A : Set N}
    (hull : ControlledHull N A) : Set hull.submodel.toModel :=
  {element | element.1 ∈ A}

theorem ControlledHull.parameters_image {N : Theory.ModelType.{0, 0, 0} T} {A : Set N}
    (hull : ControlledHull N A) :
    hull.submodel.subtype '' hull.parameters = A := by
  ext element
  constructor
  · rintro ⟨source, hsource, rfl⟩
    exact hsource
  · intro helement
    exact ⟨⟨element, hull.contains helement⟩, helement, rfl⟩

noncomputable def controlledAtomicModel (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (N : Theory.ModelType.{0, 0, 0} T) (A : Set N) :=
  let hull := controlledHull hL N A
  atomicModelOver hω (hull.submodel.toModel T) hull.parameters

theorem controlledAtomicModel_card_le (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (N : Theory.ModelType.{0, 0, 0} T) (A : Set N) :
    #(controlledAtomicModel hω hL N A) ≤ max ℵ₀ #A := by
  let hull := controlledHull hL N A
  change #(atomicModelOver hω (hull.submodel.toModel T) hull.parameters) ≤ max ℵ₀ #A
  rw [atomicModelOver_carrier]
  exact (Cardinal.mk_subtype_le _).trans hull.card_le

end AtomicBase

end

end Submission.ModelTheory
