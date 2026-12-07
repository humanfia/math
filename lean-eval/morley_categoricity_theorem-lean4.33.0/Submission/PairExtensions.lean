import Submission.HomogeneousPairs

namespace Submission.ModelTheory.Vaughtian
open FirstOrder FirstOrder.Language Cardinal
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}

def pairTheoryAmbientModel (model : Theory.ModelType.{0,0,0} (PairTheory T)) :
    Theory.ModelType.{0,0,0} T where
  Carrier := model
  struc := (LHom.sumInl : L →ᴸ PairLanguage L).reduct model
  is_model := pairTheory_reduct_models model
  nonempty' := model.nonempty'

def pairTheoryPredicateModel (model : Theory.ModelType.{0,0,0} (PairTheory T)) :
    Theory.ModelType.{0,0,0} T := by
  letI : L.Structure model := (LHom.sumInl : L →ᴸ PairLanguage L).reduct model
  letI : model ⊨ T := pairTheory_reduct_models model
  exact Theory.ModelType.of T (abstractPredicateElementarySubstructure (T := T) model)

structure PairTheoryElementaryExtension (pair : VaughtianPair T) where
  target : Theory.ModelType.{0,0,0} (PairTheory T)
  embedding :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    pair.large ↪ₑ[PairLanguage L] target

end
end Submission.ModelTheory.Vaughtian

namespace Submission.ModelTheory.Vaughtian
open FirstOrder FirstOrder.Language Cardinal
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}

def extensionPredicatePoint (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) (source : pair.small) :
    pairTheoryPredicateModel extension.target := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  let targetPoint := extension.embedding (pair.embedding source)
  refine ⟨targetPoint, ?_⟩
  change targetPoint ∈ abstractPredicateSubstructure (T := T) extension.target
  rw [mem_abstractPredicateSubstructure]
  have hsource : @Structure.RelMap (PairLanguage L) pair.large
      (pairExpansionStructure pair) 1 (predicateRelation (L := L))
      ![pair.embedding source] := ⟨source, rfl⟩
  have hmapped := (extension.embedding.map_rel (predicateRelation (L := L))
    ![pair.embedding source]).mpr hsource
  change Structure.RelMap (predicateRelation (L := L)) ![targetPoint]
  have htuple : extension.embedding ∘ ![pair.embedding source] = ![targetPoint] := by
    funext index
    rw [show index = 0 from Subsingleton.elim _ _]
    rfl
  rw [htuple] at hmapped
  exact hmapped

def extensionParameter (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) (index : Fin pair.arity) :
    pairTheoryPredicateModel extension.target :=
  extensionPredicatePoint pair extension (pair.parameters index)

@[simp] theorem extensionPredicatePoint_coe (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) (source : pair.small) :
    ((extensionPredicatePoint pair extension source).1 : extension.target) =
      extension.embedding (pair.embedding source) := by
  simp [extensionPredicatePoint]

theorem source_realize_distinguishedNoNewFormula (pair : VaughtianPair T) :
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    (distinguishedNoNewFormula pair.formula).Realize
      (pair.embedding ∘ pair.parameters) := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  rw [realize_distinguishedNoNewFormula]
  intro element hrealize
  exact pair.noNewSolutions element hrealize

theorem extension_noNewSolutions (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair)
    (element : pairTheoryAmbientModel extension.target)
    (hrealize : pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => element)
        ((abstractPredicateElementarySubstructure (T := T) extension.target).subtype ∘
          extensionParameter pair extension))) :
    ∃ source : pairTheoryPredicateModel extension.target,
      (abstractPredicateElementarySubstructure (T := T) extension.target).subtype source =
        element := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  have hsource := source_realize_distinguishedNoNewFormula pair
  have htarget := (extension.embedding.map_formula
    (distinguishedNoNewFormula pair.formula)
    (pair.embedding ∘ pair.parameters)).mpr hsource
  have hparameters : extension.embedding ∘ pair.embedding ∘ pair.parameters =
      (fun index => ((extensionParameter pair extension index).1 : extension.target)) := by
    funext index
    exact (extensionPredicatePoint_coe pair extension (pair.parameters index)).symm
  rw [hparameters] at htarget
  have hall := (realize_distinguishedNoNewFormula pair.formula
    (fun index => ((extensionParameter pair extension index).1 : extension.target))).mp htarget
  have hpredicate : (element : extension.target) ∈
      abstractPredicateSet (L := L) extension.target := by
    apply hall element
    exact hrealize
  exact ⟨⟨element, hpredicate⟩, rfl⟩

end
end Submission.ModelTheory.Vaughtian

namespace Submission.ModelTheory.Vaughtian
open FirstOrder FirstOrder.Language Cardinal
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}

def decodedPairEmbedding (model : Theory.ModelType.{0,0,0} (PairTheory T)) :
    pairTheoryPredicateModel model ↪ₑ[L] pairTheoryAmbientModel model :=
  (abstractPredicateElementarySubstructure (T := T) model).subtype

theorem decodedPairEmbedding_not_surjective (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) :
    ¬Function.Surjective (decodedPairEmbedding extension.target) := by
  intro hsurjective
  let targetOutside : pairTheoryAmbientModel extension.target :=
    extension.embedding (outsidePoint pair)
  obtain ⟨predicateSource, hsource⟩ := hsurjective targetOutside
  have htargetPredicate : (predicateSource.1 : extension.target) ∈
      abstractPredicateSet (L := L) extension.target := by
    exact (mem_abstractPredicateSubstructure (T := T) extension.target _).mp
      predicateSource.2
  have houtsidePredicate : extension.embedding (outsidePoint pair) ∈
      abstractPredicateSet (L := L) extension.target := by
    rw [← show (predicateSource.1 : extension.target) =
      extension.embedding (outsidePoint pair) from hsource]
    exact htargetPredicate
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  have htargetRel : @Structure.RelMap (PairLanguage L) extension.target
      extension.target.struc 1 (predicateRelation (L := L))
      ![extension.embedding (outsidePoint pair)] := houtsidePredicate
  have hsourceRel := (extension.embedding.map_rel (predicateRelation (L := L))
    ![outsidePoint pair]).mp (by
      have htuple : extension.embedding ∘ ![outsidePoint pair] =
          ![extension.embedding (outsidePoint pair)] := by
        funext index
        rw [show index = 0 from Subsingleton.elim _ _]
        rfl
      rw [htuple]
      exact htargetRel)
  exact outsidePoint_not_mem pair hsourceRel

end
end Submission.ModelTheory.Vaughtian

namespace Submission.ModelTheory.Vaughtian
open FirstOrder FirstOrder.Language Cardinal
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}

def extensionSolutionPoint (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) (index : ℕ) :
    pairTheoryPredicateModel extension.target :=
  extensionPredicatePoint pair extension (solutionEmbedding pair index).1

theorem extensionSolutionPoint_realize (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) (index : ℕ) :
    pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => extensionSolutionPoint pair extension index)
        (extensionParameter pair extension)) := by
  letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
  letI : L.Structure extension.target :=
    (LHom.sumInl : L →ᴸ PairLanguage L).reduct extension.target
  let sourceSolution := (solutionEmbedding pair index).1
  have hsource : pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => sourceSolution) pair.parameters) :=
    (solutionEmbedding pair index).2
  have hlarge := (pair.embedding.map_formula pair.formula
    (Sum.elim (fun _ : Fin 1 => sourceSolution) pair.parameters)).mpr hsource
  have hlarge' : pair.formula.Realize
      (Sum.elim (fun _ : Fin 1 => pair.embedding sourceSolution)
        (pair.embedding ∘ pair.parameters)) := by
    rw [show Sum.elim (fun _ : Fin 1 => pair.embedding sourceSolution)
        (pair.embedding ∘ pair.parameters) =
      pair.embedding ∘ Sum.elim (fun _ : Fin 1 => sourceSolution) pair.parameters by
        funext tupleIndex
        cases tupleIndex <;> rfl]
    exact hlarge
  have htarget := (reductElementaryEmbedding extension.embedding).map_formula pair.formula
    (Sum.elim (fun _ : Fin 1 => pair.embedding sourceSolution)
      (pair.embedding ∘ pair.parameters)) |>.mpr hlarge'
  let predicateTuple : Fin 1 ⊕ Fin pair.arity →
      pairTheoryPredicateModel extension.target :=
    Sum.elim (fun _ => extensionSolutionPoint pair extension index)
      (extensionParameter pair extension)
  have htuple :
      (decodedPairEmbedding extension.target) ∘ predicateTuple =
        extension.embedding ∘
          Sum.elim (fun _ : Fin 1 => pair.embedding sourceSolution)
            (pair.embedding ∘ pair.parameters) := by
    funext tupleIndex
    cases tupleIndex with
    | inl _ =>
        change extension.embedding (pair.embedding (solutionEmbedding pair index).1) =
          extension.embedding (pair.embedding sourceSolution)
        rfl
    | inr parameterIndex =>
        change extension.embedding (pair.embedding (pair.parameters parameterIndex)) =
          extension.embedding (pair.embedding (pair.parameters parameterIndex))
        rfl
  apply (decodedPairEmbedding extension.target).map_formula pair.formula predicateTuple |>.mp
  rw [htuple]
  exact htarget

def extensionSolutionEmbedding (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) :
    ℕ ↪ FormulaSolution (pairTheoryPredicateModel extension.target) pair.formula
      (extensionParameter pair extension) where
  toFun index := ⟨extensionSolutionPoint pair extension index,
    extensionSolutionPoint_realize pair extension index⟩
  inj' := by
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    intro left right hequal
    apply (solutionEmbedding pair).injective
    apply Subtype.ext
    apply pair.embedding.injective
    apply extension.embedding.injective
    exact congrArg (fun solution => ((solution.1.1 : extension.target))) hequal

end
end Submission.ModelTheory.Vaughtian

namespace Submission.ModelTheory.Vaughtian
open FirstOrder FirstOrder.Language Cardinal
noncomputable section
variable {L : Language.{0,0}} {T : L.Theory}

def extensionSmallEmbedding (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) :
    pair.small ↪ₑ[L] pairTheoryPredicateModel extension.target where
  toFun := extensionPredicatePoint pair extension
  map_formula' := by
    intro arity formula tuple
    letI : (PairLanguage L).Structure pair.large := pairExpansionStructure pair
    letI : L.Structure extension.target :=
      (LHom.sumInl : L →ᴸ PairLanguage L).reduct extension.target
    rw [← (decodedPairEmbedding extension.target).map_formula formula
      (extensionPredicatePoint pair extension ∘ tuple)]
    have htuple :
        (decodedPairEmbedding extension.target) ∘
            (extensionPredicatePoint pair extension ∘ tuple) =
          (reductElementaryEmbedding extension.embedding).comp pair.embedding ∘ tuple := by
      funext index
      change extension.embedding (pair.embedding (tuple index)) =
        extension.embedding (pair.embedding (tuple index))
      rfl
    rw [htuple]
    exact ((reductElementaryEmbedding extension.embedding).comp pair.embedding).map_formula
      formula tuple

def decodedExtensionPair (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) : VaughtianPair T where
  small := pairTheoryPredicateModel extension.target
  large := pairTheoryAmbientModel extension.target
  embedding := decodedPairEmbedding extension.target
  proper := decodedPairEmbedding_not_surjective pair extension
  arity := pair.arity
  formula := pair.formula
  parameters := extensionParameter pair extension
  infinite := Infinite.of_injective (extensionSolutionEmbedding pair extension)
    (extensionSolutionEmbedding pair extension).injective
  noNewSolutions := extension_noNewSolutions pair extension

def decodedPairExtension (pair : VaughtianPair T)
    (extension : PairTheoryElementaryExtension pair) :
    PairExtension pair (decodedExtensionPair pair extension) where
  smallEmbedding := extensionSmallEmbedding pair extension
  largeEmbedding := by
    change pair.large ↪ₑ[L] pairTheoryAmbientModel extension.target
    exact @reductElementaryEmbedding L pair.large extension.target
      (pairExpansionStructure pair) extension.target.struc extension.embedding
  commutes := by
    intro element
    change extension.embedding (pair.embedding element) =
      extension.embedding (pair.embedding element)
    rfl

end
end Submission.ModelTheory.Vaughtian
