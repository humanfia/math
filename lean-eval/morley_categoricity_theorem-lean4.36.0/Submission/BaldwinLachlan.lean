import Submission.StronglyMinimal

namespace Submission.ModelTheory
open Cardinal FirstOrder FirstOrder.Language
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}
namespace BaldwinLachlan
open StronglyMinimal Lachlan Vaughtian DefinableChain

private noncomputable def vaughtianPair_of_spanning_range
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (embedding : source ↪ₑ[L] target)
    (hproper : ¬Function.Surjective embedding)
    (hbase : ∀ element : witness.base, ∃ preimage, embedding preimage = targetEmbedding element)
    (hdomain : ∀ point : witness.Point target targetEmbedding,
      ∃ preimage, embedding preimage = point.1) :
    VaughtianPair T := by
  let presentation := unaryFormulaPresentation witness.base witness.namedFormula
  let sourceParameters : Fin presentation.arity → source := fun index =>
    Classical.choose (hbase (presentation.parameters index))
  have hparameters : embedding ∘ sourceParameters =
      targetEmbedding ∘ presentation.parameters := by
    funext index
    exact Classical.choose_spec (hbase (presentation.parameters index))
  have htargetInfinite : Infinite
      (FormulaSolution target presentation.formula (embedding ∘ sourceParameters)) := by
    rw [hparameters]
    exact witness.pointInfinite targetEmbedding
  exact {
    small := source
    large := target
    embedding := embedding
    proper := hproper
    arity := presentation.arity
    formula := presentation.formula
    parameters := sourceParameters
    infinite := formulaSolution_infinite_of_elementaryEmbedding embedding presentation.formula
      sourceParameters htargetInfinite
    noNewSolutions := by
      intro element helement
      have hpoint : presentation.formula.Realize
          (Sum.elim (fun _ : Fin 1 => element)
            (targetEmbedding ∘ presentation.parameters)) := by
        rw [← hparameters]
        exact helement
      exact hdomain ⟨element, hpoint⟩
  }

private theorem spanning_basis_subset_range
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (basis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (embedding : source ↪ₑ[L] target)
    (hbase : ∀ element : witness.base, ∃ preimage, embedding preimage = targetEmbedding element)
    (hbasis : ∀ element : basis.carrier, ∃ preimage, embedding preimage = element.1.1) :
    ∀ point : witness.Point target targetEmbedding,
      ∃ preimage, embedding preimage = point.1 := by
  intro point
  have hspan := basis.spans (Set.mem_univ point)
  rw [Set.empty_union] at hspan
  have hparameters : witness.parameterSet targetEmbedding basis.carrier ⊆
      Set.range embedding := by
    intro parameter hparameter
    rcases hparameter with ⟨baseElement, rfl⟩ | ⟨basisPoint, hbasisPoint, rfl⟩
    · exact hbase baseElement
    · exact hbasis ⟨basisPoint, hbasisPoint⟩
  rcases hspan with ⟨solution, hdefinable, hfinite, hpoint⟩
  exact elementaryEmbedding_range_algebraicallyClosed embedding point.1
    ⟨solution, hdefinable.mono hparameters, hfinite, hpoint⟩

theorem elementaryEmbedding_surjective_of_spanning_basis
    (hnoPair : HasNoVaughtianPair T)
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (basis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (embedding : source ↪ₑ[L] target)
    (hbase : ∀ element : witness.base, ∃ preimage, embedding preimage = targetEmbedding element)
    (hbasis : ∀ element : basis.carrier, ∃ preimage, embedding preimage = element.1.1) :
    Function.Surjective embedding := by
  let hdomain := spanning_basis_subset_range witness targetEmbedding basis embedding hbase hbasis
  by_contra hproper
  exact hnoPair ⟨vaughtianPair_of_spanning_range witness targetEmbedding embedding hproper hbase
    hdomain⟩

private noncomputable def controlledHullParameterEquiv
    (hL : L.card ≤ ℵ₀) (target : Theory.ModelType.{0,0,0} T) (parameters : Set target) :
    let hull := AtomicBase.controlledHull hL target parameters
    ParameterEquiv (L := L) hull.parameters parameters := by
  let hull := AtomicBase.controlledHull hL target parameters
  let raw := ElementaryEmbedding.parameterEquiv hull.submodel.subtype hull.parameters
  exact ParameterEquiv.castTarget hull.parameters_image raw

private def controlledHullParameter
    (hL : L.card ≤ ℵ₀) (target : Theory.ModelType.{0,0,0} T) (parameters : Set target)
    (parameter : parameters) :
    (AtomicBase.controlledHull hL target parameters).parameters :=
  ⟨⟨parameter.1, (AtomicBase.controlledHull hL target parameters).contains parameter.2⟩,
    parameter.2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem controlledHullParameterEquiv_apply
    (hL : L.card ≤ ℵ₀) (target : Theory.ModelType.{0,0,0} T) (parameters : Set target)
    (parameter : (AtomicBase.controlledHull hL target parameters).parameters) :
    (((controlledHullParameterEquiv hL target parameters).toEquiv parameter : parameters) : target) =
      parameter.1.1 := by
  unfold controlledHullParameterEquiv
  rw [ParameterEquiv.castTarget_apply]
  rfl

private theorem controlledHullParameterEquiv_parameter
    (hL : L.card ≤ ℵ₀) (target : Theory.ModelType.{0,0,0} T) (parameters : Set target)
    (parameter : parameters) :
    (controlledHullParameterEquiv hL target parameters).toEquiv
      (controlledHullParameter hL target parameters parameter) = parameter := by
  apply Subtype.ext
  exact controlledHullParameterEquiv_apply hL target parameters _

private noncomputable def controlledAtomicSource
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (target : Theory.ModelType.{0,0,0} T) (parameters : Set target) :
    Theory.ModelType.{0,0,0} T := by
  let hull := AtomicBase.controlledHull hL target parameters
  let parameterModel := atomicModelOver hω (hull.submodel.toModel T) hull.parameters
  let parameterEmbedding := atomicModelElementaryEmbedding hω
    (hull.submodel.toModel T) hull.parameters
  letI : L.Structure parameterModel :=
    (L.lhomWithConstants hull.parameters).reduct parameterModel
  let reductEmbedding := AtomicBase.reductConstantsEmbedding (L := L) parameterEmbedding
  change parameterModel ↪ₑ[L] hull.submodel.toModel T at reductEmbedding
  exact {
    Carrier := parameterModel
    is_model := (reductEmbedding.theory_model_iff T).mpr (hull.submodel.toModel T).is_model
  }

private noncomputable def controlledAtomicEmbedding
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (target : Theory.ModelType.{0,0,0} T) (parameters : Set target) :
    controlledAtomicSource hω hL target parameters ↪ₑ[L] target := by
  let hull := AtomicBase.controlledHull hL target parameters
  let parameterModel := atomicModelOver hω (hull.submodel.toModel T) hull.parameters
  let parameterEmbedding := atomicModelElementaryEmbedding hω
    (hull.submodel.toModel T) hull.parameters
  letI : L.Structure parameterModel :=
    (L.lhomWithConstants hull.parameters).reduct parameterModel
  let reductEmbedding := AtomicBase.reductConstantsEmbedding (L := L) parameterEmbedding
  change controlledAtomicSource hω hL target parameters ↪ₑ[L]
    hull.submodel.toModel T at reductEmbedding
  exact hull.submodel.subtype.comp reductEmbedding

private theorem controlledAtomicEmbedding_apply
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (target : Theory.ModelType.{0,0,0} T) (parameters : Set target)
    (element : controlledAtomicSource hω hL target parameters) :
    controlledAtomicEmbedding hω hL target parameters element = element.1.1 := by
  let hull := AtomicBase.controlledHull hL target parameters
  change ((atomicModelElementaryEmbedding hω (hull.submodel.toModel T) hull.parameters)
    (show atomicModelOver hω (hull.submodel.toModel T) hull.parameters from element)).1 =
      element.1.1
  rw [atomicModelElementaryEmbedding_apply]

private theorem controlledAtomicSource_card_le
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (target : Theory.ModelType.{0,0,0} T) (parameters : Set target) :
    #(controlledAtomicSource hω hL target parameters) ≤ max ℵ₀ #parameters := by
  change #(AtomicBase.controlledAtomicModel hω hL target parameters) ≤ max ℵ₀ #parameters
  exact AtomicBase.controlledAtomicModel_card_le hω hL target parameters

private noncomputable def controlledAtomicParameter
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (target : Theory.ModelType.{0,0,0} T) (parameters : Set target)
    (parameter : parameters) : controlledAtomicSource hω hL target parameters := by
  let hull := AtomicBase.controlledHull hL target parameters
  let hullParameter := controlledHullParameter hL target parameters parameter
  exact parameterValue (L := L)
    (P := atomicModelOver hω (hull.submodel.toModel T) hull.parameters) hullParameter

private theorem controlledAtomicParameter_embedding
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (target : Theory.ModelType.{0,0,0} T) (parameters : Set target)
    (parameter : parameters) :
    controlledAtomicEmbedding hω hL target parameters
      (controlledAtomicParameter hω hL target parameters parameter) = parameter.1 := by
  let hull := AtomicBase.controlledHull hL target parameters
  let hullParameter := controlledHullParameter hL target parameters parameter
  let source := controlledAtomicParameter hω hL target parameters parameter
  rw [controlledAtomicEmbedding_apply]
  let parameterModel := atomicModelOver hω (hull.submodel.toModel T) hull.parameters
  let parameterEmbedding := atomicModelElementaryEmbedding hω
    (hull.submodel.toModel T) hull.parameters
  have hmap := parameterEmbedding.map_fun
    (show L[[hull.parameters]].Functions 0 from Sum.inr hullParameter)
    (default : Fin 0 → parameterModel)
  change parameterEmbedding (parameterValue (L := L) (P := parameterModel) hullParameter) =
    parameterValue (L := L) (P := hull.submodel.toModel T) hullParameter at hmap
  calc
    source.1.1 = (parameterEmbedding (show parameterModel from source)).1 := by
      rw [atomicModelElementaryEmbedding_apply]
    _ = (parameterValue (L := L) (P := hull.submodel.toModel T) hullParameter).1 :=
      congrArg Subtype.val hmap
    _ = parameter.1 := rfl

private theorem controlledAtomic_parameter_preimage
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (target : Theory.ModelType.{0,0,0} T) (parameters : Set target)
    (parameter : parameters) :
    ∃ source : controlledAtomicSource hω hL target parameters,
      controlledAtomicEmbedding hω hL target parameters source = parameter.1 :=
  ⟨controlledAtomicParameter hω hL target parameters parameter,
    controlledAtomicParameter_embedding hω hL target parameters parameter⟩

private def elementaryEmbeddingChangeTarget
    {source target : Type} (sourceStructure : L.Structure source)
    {targetStructure targetStructure' : L.Structure target}
    (hstructure : targetStructure = targetStructure')
    (embedding : @ElementaryEmbedding L source target sourceStructure targetStructure) :
    @ElementaryEmbedding L source target sourceStructure targetStructure' := by
  subst targetStructure'
  exact embedding

private theorem elementaryEmbeddingChangeTarget_toFun
    {source target : Type} (sourceStructure : L.Structure source)
    {targetStructure targetStructure' : L.Structure target}
    (hstructure : targetStructure = targetStructure')
    (embedding : @ElementaryEmbedding L source target sourceStructure targetStructure)
    (element : source) :
    @ElementaryEmbedding.toFun L source target sourceStructure targetStructure'
        (@elementaryEmbeddingChangeTarget L source target sourceStructure targetStructure
          targetStructure' hstructure embedding) element =
      @ElementaryEmbedding.toFun L source target sourceStructure targetStructure embedding element := by
  subst targetStructure'
  rfl

noncomputable def elementaryEquivOfSurjective
    {source target : Theory.ModelType.{0,0,0} T}
    (embedding : source ↪ₑ[L] target) (hsurjective : Function.Surjective embedding) :
    source ≃[L] target where
  toEquiv := Equiv.ofBijective embedding ⟨embedding.injective, hsurjective⟩
  map_fun' := embedding.map_fun
  map_rel' := embedding.map_rel

private noncomputable def controlledAtomicTargetEmbedding
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (source target : Theory.ModelType.{0,0,0} T)
    (sourceParameters : Set source) (targetParameters : Set target)
    (parameterEquiv : ParameterEquiv (L := L) sourceParameters targetParameters) :
    controlledAtomicSource hω hL source sourceParameters ↪ₑ[L] target := by
  let hull := AtomicBase.controlledHull hL source sourceParameters
  let hullEquiv := (controlledHullParameterEquiv hL source sourceParameters).trans parameterEquiv
  let targetParameterModel : Theory.ModelType.{0,0,0}
      (TheoryOver (L := L) targetParameters) :=
    Theory.ModelType.of (TheoryOver (L := L) targetParameters) target
  let targetComap := hullEquiv.comapModel targetParameterModel
  let expandedEmbedding := hω.atomicModelOverEmbedding
    (hull.submodel.toModel T) hull.parameters targetComap
  let sourceParameterModel := atomicModelOver hω (hull.submodel.toModel T) hull.parameters
  letI : L.Structure sourceParameterModel :=
    (L.lhomWithConstants hull.parameters).reduct sourceParameterModel
  letI : L.Structure targetComap :=
    (L.lhomWithConstants hull.parameters).reduct targetComap
  let reductEmbedding := AtomicBase.reductConstantsEmbedding (L := L) expandedEmbedding
  have htargetStructure :
      @LHom.reduct L L[[hull.parameters]] (L.lhomWithConstants hull.parameters)
          target targetComap.struc = target.struc := by
    exact hullEquiv.comapModel_reduct_struc targetParameterModel
  let changed : @ElementaryEmbedding L sourceParameterModel target _ target.struc :=
    elementaryEmbeddingChangeTarget _ htargetStructure reductEmbedding
  change controlledAtomicSource hω hL source sourceParameters ↪ₑ[L] target at changed
  exact changed

set_option backward.isDefEq.respectTransparency false in
private theorem controlledAtomicTargetEmbedding_parameter
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀)
    (source target : Theory.ModelType.{0,0,0} T)
    (sourceParameters : Set source) (targetParameters : Set target)
    (parameterEquiv : ParameterEquiv (L := L) sourceParameters targetParameters)
    (parameter : sourceParameters) :
    controlledAtomicTargetEmbedding hω hL source target sourceParameters targetParameters
        parameterEquiv (controlledAtomicParameter hω hL source sourceParameters parameter) =
      (parameterEquiv.toEquiv parameter).1 := by
  let hull := AtomicBase.controlledHull hL source sourceParameters
  let baseEquiv := controlledHullParameterEquiv hL source sourceParameters
  let hullEquiv := baseEquiv.trans parameterEquiv
  let hullParameter := controlledHullParameter hL source sourceParameters parameter
  let sourceParameterModel := atomicModelOver hω (hull.submodel.toModel T) hull.parameters
  let targetParameterModel : Theory.ModelType.{0,0,0}
      (TheoryOver (L := L) targetParameters) :=
    Theory.ModelType.of (TheoryOver (L := L) targetParameters) target
  let targetComap := hullEquiv.comapModel targetParameterModel
  let expandedEmbedding := hω.atomicModelOverEmbedding
    (hull.submodel.toModel T) hull.parameters targetComap
  have hmap := expandedEmbedding.map_fun
    (show L[[hull.parameters]].Functions 0 from Sum.inr hullParameter)
    (default : Fin 0 → sourceParameterModel)
  have hmap' : expandedEmbedding
      (parameterValue (L := L) (P := sourceParameterModel) hullParameter) =
      parameterValue (L := L) (P := targetComap) hullParameter := by
    have harguments : expandedEmbedding ∘ (default : Fin 0 → sourceParameterModel) =
        (default : Fin 0 → targetComap) := by
      funext index
      exact Fin.elim0 index
    rw [harguments] at hmap
    exact hmap
  have htargetParameter : parameterValue (L := L) (P := targetComap) hullParameter =
      (hullEquiv.toEquiv hullParameter).1 := by
    rw [hullEquiv.comapModel_parameterValue targetParameterModel]
    rfl
  have hhullParameter : hullEquiv.toEquiv hullParameter =
      parameterEquiv.toEquiv parameter := by
    change parameterEquiv.toEquiv (baseEquiv.toEquiv hullParameter) = _
    rw [controlledHullParameterEquiv_parameter]
  have hembeddingValue : expandedEmbedding
      (show sourceParameterModel from
        controlledAtomicParameter hω hL source sourceParameters parameter) =
      (parameterEquiv.toEquiv parameter).1 := by
    change expandedEmbedding
      (parameterValue (L := L) (P := sourceParameterModel) hullParameter) = _
    rw [hmap', htargetParameter, hhullParameter]
  let sourceStructure : L.Structure sourceParameterModel :=
    (L.lhomWithConstants hull.parameters).reduct sourceParameterModel
  let targetStructure : L.Structure target :=
    (L.lhomWithConstants hull.parameters).reduct targetComap
  let reductEmbedding : @ElementaryEmbedding L sourceParameterModel targetComap
      sourceStructure targetStructure :=
    AtomicBase.reductConstantsEmbedding (L := L) expandedEmbedding
  have htargetStructure : targetStructure = target.struc := by
    have hcomap := @ParameterEquiv.comapModel_reduct_struc L
      (hull.submodel.toModel T) (hull.submodel.toModel T).struc target target.struc
      hull.parameters targetParameters hullEquiv targetParameterModel
    change targetStructure = target.struc at hcomap
    exact hcomap
  change @ElementaryEmbedding.toFun L sourceParameterModel target sourceStructure target.struc
      (@elementaryEmbeddingChangeTarget L sourceParameterModel target sourceStructure
        targetStructure target.struc htargetStructure reductEmbedding)
      (parameterValue (L := L) (P := sourceParameterModel) hullParameter) = _
  rw [elementaryEmbeddingChangeTarget_toFun]
  exact hembeddingValue

theorem basis_cardinal_eq_model
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hnoPair : HasNoVaughtianPair T)
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0,0,0} T}
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (basis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (htarget : ℵ₀ < #target) :
    #basis.carrier = #target := by
  let parameters := witness.parameterSet targetEmbedding basis.carrier
  let source := controlledAtomicSource hω hL target parameters
  let embedding := controlledAtomicEmbedding hω hL target parameters
  have hbase : ∀ element : witness.base,
      ∃ preimage : source, embedding preimage = targetEmbedding element := by
    intro element
    let parameter : parameters :=
      ⟨targetEmbedding element, Set.mem_union_left _ ⟨element, rfl⟩⟩
    exact controlledAtomic_parameter_preimage hω hL target parameters parameter
  have hbasis : ∀ element : basis.carrier,
      ∃ preimage : source, embedding preimage = element.1.1 := by
    intro element
    let parameter : parameters :=
      ⟨element.1.1, Set.mem_union_right _ ⟨element.1, element.2, rfl⟩⟩
    exact controlledAtomic_parameter_preimage hω hL target parameters parameter
  have hsurjective : Function.Surjective embedding :=
    elementaryEmbedding_surjective_of_spanning_basis hnoPair witness targetEmbedding basis
      embedding hbase hbasis
  have htargetBound : #target ≤ max ℵ₀ #basis.carrier := by
    calc
      #target ≤ #source := Cardinal.mk_le_of_surjective hsurjective
      _ ≤ max ℵ₀ #parameters := controlledAtomicSource_card_le hω hL target parameters
      _ ≤ max ℵ₀ #basis.carrier := max_le (le_max_left _ _)
        (witness.parameterSet_card_le targetEmbedding basis.carrier)
  have hbasisUncountable : ℵ₀ ≤ #basis.carrier := by
    by_contra hnot
    have hbasisCountable : #basis.carrier ≤ ℵ₀ := le_of_lt (lt_of_not_ge hnot)
    have htargetCountable : #target ≤ ℵ₀ := by
      calc
        #target ≤ max ℵ₀ #basis.carrier := htargetBound
        _ = ℵ₀ := max_eq_left hbasisCountable
    exact (not_le_of_gt htarget) htargetCountable
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le
      (fun point : witness.Point target targetEmbedding => point ∈ basis.carrier)).trans
      (Cardinal.mk_subtype_le (fun element : target =>
        element ∈ witness.domainSet target targetEmbedding))
  · simpa only [max_eq_right hbasisUncountable] using htargetBound

private theorem controlledAtomicEmbedding_surjective
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hnoPair : HasNoVaughtianPair T)
    (witness : StronglyMinimalWitness T)
    {target : Theory.ModelType.{0,0,0} T}
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (basis : witness.SMBasis targetEmbedding ∅ Set.univ) :
    Function.Surjective (controlledAtomicEmbedding hω hL target
      (witness.parameterSet targetEmbedding basis.carrier)) := by
  let parameters := witness.parameterSet targetEmbedding basis.carrier
  let source := controlledAtomicSource hω hL target parameters
  let embedding := controlledAtomicEmbedding hω hL target parameters
  have hbase : ∀ element : witness.base,
      ∃ preimage : source, embedding preimage = targetEmbedding element := by
    intro element
    let parameter : parameters :=
      ⟨targetEmbedding element, Set.mem_union_left _ ⟨element, rfl⟩⟩
    exact controlledAtomic_parameter_preimage hω hL target parameters parameter
  have hbasis : ∀ element : basis.carrier,
      ∃ preimage : source, embedding preimage = element.1.1 := by
    intro element
    let parameter : parameters :=
      ⟨element.1.1, Set.mem_union_right _ ⟨element.1, element.2, rfl⟩⟩
    exact controlledAtomic_parameter_preimage hω hL target parameters parameter
  exact elementaryEmbedding_surjective_of_spanning_basis hnoPair witness targetEmbedding basis
    embedding hbase hbasis

noncomputable def modelsEmbeddingOfBasisEquiv
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hnoPair : HasNoVaughtianPair T)
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (sourceEmbedding : witness.base ↪ₑ[L] source)
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier) :
    source ↪ₑ[L] target := by
  let sourceParameters := witness.parameterSet sourceEmbedding sourceBasis.carrier
  let targetParameters := witness.parameterSet targetEmbedding targetBasis.carrier
  let parameterEquiv := witness.basisParameterEquiv sourceBasis targetBasis basisEquiv
  let sourceAtomicEmbedding := controlledAtomicEmbedding hω hL source sourceParameters
  let sourceAtomicEquiv := elementaryEquivOfSurjective sourceAtomicEmbedding
    (controlledAtomicEmbedding_surjective hω hL hnoPair witness sourceEmbedding sourceBasis)
  let targetEmbeddingFromAtomic := controlledAtomicTargetEmbedding hω hL source target
    sourceParameters targetParameters parameterEquiv
  exact targetEmbeddingFromAtomic.comp sourceAtomicEquiv.symm.toElementaryEmbedding

theorem modelsEmbeddingOfBasisEquiv_map_base
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hnoPair : HasNoVaughtianPair T)
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (sourceEmbedding : witness.base ↪ₑ[L] source)
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (element : witness.base) :
    modelsEmbeddingOfBasisEquiv hω hL hnoPair witness sourceEmbedding targetEmbedding
      sourceBasis targetBasis basisEquiv (sourceEmbedding element) = targetEmbedding element := by
  let sourceParameters := witness.parameterSet sourceEmbedding sourceBasis.carrier
  let targetParameters := witness.parameterSet targetEmbedding targetBasis.carrier
  let parameterEquiv := witness.basisParameterEquiv sourceBasis targetBasis basisEquiv
  let sourceAtomicEmbedding := controlledAtomicEmbedding hω hL source sourceParameters
  let sourceAtomicEquiv := elementaryEquivOfSurjective sourceAtomicEmbedding
    (controlledAtomicEmbedding_surjective hω hL hnoPair witness sourceEmbedding sourceBasis)
  let targetEmbeddingFromAtomic := controlledAtomicTargetEmbedding hω hL source target
    sourceParameters targetParameters parameterEquiv
  let sourceParameter : sourceParameters :=
    ⟨sourceEmbedding element, Set.mem_union_left _ ⟨element, rfl⟩⟩
  let atomicParameter := controlledAtomicParameter hω hL source sourceParameters sourceParameter
  have hatomicSource : sourceAtomicEmbedding atomicParameter = sourceEmbedding element :=
    controlledAtomicParameter_embedding hω hL source sourceParameters sourceParameter
  have hinverse : sourceAtomicEquiv.symm (sourceEmbedding element) = atomicParameter := by
    rw [← hatomicSource]
    exact sourceAtomicEquiv.toEquiv.symm_apply_apply atomicParameter
  change targetEmbeddingFromAtomic (sourceAtomicEquiv.symm (sourceEmbedding element)) = _
  rw [hinverse, controlledAtomicTargetEmbedding_parameter]
  exact witness.basisParameterEquiv_map_base sourceBasis targetBasis basisEquiv element

theorem modelsEmbeddingOfBasisEquiv_map_basis
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hnoPair : HasNoVaughtianPair T)
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (sourceEmbedding : witness.base ↪ₑ[L] source)
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier)
    (element : sourceBasis.carrier) :
    modelsEmbeddingOfBasisEquiv hω hL hnoPair witness sourceEmbedding targetEmbedding
      sourceBasis targetBasis basisEquiv element.1.1 = (basisEquiv element).1.1 := by
  let sourceParameters := witness.parameterSet sourceEmbedding sourceBasis.carrier
  let targetParameters := witness.parameterSet targetEmbedding targetBasis.carrier
  let parameterEquiv := witness.basisParameterEquiv sourceBasis targetBasis basisEquiv
  let sourceAtomicEmbedding := controlledAtomicEmbedding hω hL source sourceParameters
  let sourceAtomicEquiv := elementaryEquivOfSurjective sourceAtomicEmbedding
    (controlledAtomicEmbedding_surjective hω hL hnoPair witness sourceEmbedding sourceBasis)
  let targetEmbeddingFromAtomic := controlledAtomicTargetEmbedding hω hL source target
    sourceParameters targetParameters parameterEquiv
  let sourceParameter : sourceParameters :=
    ⟨element.1.1, Set.mem_union_right _ ⟨element.1, element.2, rfl⟩⟩
  let atomicParameter := controlledAtomicParameter hω hL source sourceParameters sourceParameter
  have hatomicSource : sourceAtomicEmbedding atomicParameter = element.1.1 :=
    controlledAtomicParameter_embedding hω hL source sourceParameters sourceParameter
  have hinverse : sourceAtomicEquiv.symm element.1.1 = atomicParameter := by
    rw [← hatomicSource]
    exact sourceAtomicEquiv.toEquiv.symm_apply_apply atomicParameter
  change targetEmbeddingFromAtomic (sourceAtomicEquiv.symm element.1.1) = _
  rw [hinverse, controlledAtomicTargetEmbedding_parameter]
  exact witness.basisParameterEquiv_map_basis sourceBasis targetBasis basisEquiv element

theorem modelsEmbeddingOfBasisEquiv_surjective
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hnoPair : HasNoVaughtianPair T)
    (witness : StronglyMinimalWitness T)
    {source target : Theory.ModelType.{0,0,0} T}
    (sourceEmbedding : witness.base ↪ₑ[L] source)
    (targetEmbedding : witness.base ↪ₑ[L] target)
    (sourceBasis : witness.SMBasis sourceEmbedding ∅ Set.univ)
    (targetBasis : witness.SMBasis targetEmbedding ∅ Set.univ)
    (basisEquiv : sourceBasis.carrier ≃ targetBasis.carrier) :
    Function.Surjective (modelsEmbeddingOfBasisEquiv hω hL hnoPair witness
      sourceEmbedding targetEmbedding sourceBasis targetBasis basisEquiv) := by
  let embedding := modelsEmbeddingOfBasisEquiv hω hL hnoPair witness
    sourceEmbedding targetEmbedding sourceBasis targetBasis basisEquiv
  have hbase : ∀ element : witness.base,
      ∃ preimage, embedding preimage = targetEmbedding element := by
    intro element
    exact ⟨sourceEmbedding element,
      modelsEmbeddingOfBasisEquiv_map_base hω hL hnoPair witness sourceEmbedding
        targetEmbedding sourceBasis targetBasis basisEquiv element⟩
  have hbasis : ∀ element : targetBasis.carrier,
      ∃ preimage, embedding preimage = element.1.1 := by
    intro element
    let sourceElement := basisEquiv.symm element
    refine ⟨sourceElement.1.1, ?_⟩
    calc
      embedding sourceElement.1.1 = (basisEquiv sourceElement).1.1 :=
        modelsEmbeddingOfBasisEquiv_map_basis hω hL hnoPair witness sourceEmbedding
          targetEmbedding sourceBasis targetBasis basisEquiv sourceElement
      _ = element.1.1 := congrArg (fun point : targetBasis.carrier => point.1.1)
        (basisEquiv.apply_symm_apply element)
  exact elementaryEmbedding_surjective_of_spanning_basis hnoPair witness targetEmbedding
    targetBasis embedding hbase hbasis

theorem models_iso_of_mk_eq
    (hω : OmegaStable T) (hL : L.card ≤ ℵ₀) (hT : T.IsComplete)
    (hInf : ∀ candidate : Theory.ModelType.{0,0,0} T, Infinite candidate)
    (hnoPair : HasNoVaughtianPair T)
    (source target : Theory.ModelType.{0,0,0} T)
    (hsource : ℵ₀ < #source) (htarget : ℵ₀ < #target)
    (hcard : #source = #target) :
    Nonempty (source ≃[L] target) := by
  let witness := stronglyMinimalWitness hω hL hT hInf hnoPair
  let sourceEmbedding := witness.embedding source
  let targetEmbedding := witness.embedding target
  let sourceBasis := witness.basis sourceEmbedding ∅ Set.univ
  let targetBasis := witness.basis targetEmbedding ∅ Set.univ
  have hbasisCard : #sourceBasis.carrier = #targetBasis.carrier :=
    (basis_cardinal_eq_model hω hL hnoPair witness sourceEmbedding sourceBasis hsource).trans
      (hcard.trans
        (basis_cardinal_eq_model hω hL hnoPair witness targetEmbedding targetBasis htarget).symm)
  let basisEquiv := Classical.choice (Cardinal.eq.mp hbasisCard)
  let embedding := modelsEmbeddingOfBasisEquiv hω hL hnoPair witness sourceEmbedding
    targetEmbedding sourceBasis targetBasis basisEquiv
  have hsurjective := modelsEmbeddingOfBasisEquiv_surjective hω hL hnoPair witness
    sourceEmbedding targetEmbedding sourceBasis targetBasis basisEquiv
  exact ⟨elementaryEquivOfSurjective embedding hsurjective⟩

theorem omegaStable_noVaughtianPair_categorical
    (hL : L.card ≤ ℵ₀) (hT : T.IsComplete)
    (hInf : ∀ candidate : Theory.ModelType.{0,0,0} T, Infinite candidate)
    (hω : OmegaStable T) (hnoPair : HasNoVaughtianPair T)
    {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) :
    μ.Categorical T := by
  intro source target hsource htarget
  apply models_iso_of_mk_eq hω hL hT hInf hnoPair source target
  · simpa only [hsource] using hμ
  · simpa only [htarget] using hμ
  · exact hsource.trans htarget.symm

end BaldwinLachlan
end
end Submission.ModelTheory
