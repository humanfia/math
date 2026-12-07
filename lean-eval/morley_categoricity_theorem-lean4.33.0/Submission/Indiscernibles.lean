import Mathlib.ModelTheory.Skolem
import Mathlib.Order.Filter.Ultrafilter.Basic
import Submission.OrderRamsey
import Submission.PrimeOver

open Cardinal

namespace Submission.ModelTheory

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}}
variable {M : Type w} [L.Structure M] [Nonempty M]

/-- The complete one-types over `A` realized by the ambient structure. -/
def RealizedOneTypesOver (A : Set M) : Set (TypeOver (L := L) A (Fin 1)) :=
  Set.range (typeOverOf (L := L) A)

/-- A structure is type-rich over `A` when it realizes uncountably many one-types over `A`. -/
def IsTypeRichOver (A : Set M) : Prop :=
  ℵ₀ < #(RealizedOneTypesOver (L := L) A)

/-- A structure is type-rich when it is type-rich over some countable parameter set. -/
def IsTypeRichModel (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  ∃ A : Set M, #A ≤ ℵ₀ ∧ IsTypeRichOver (L := L) A

/-- A structure is type-sparse when it realizes only countably many one-types over every
countable parameter set. -/
def IsTypeSparseModel (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M] : Prop :=
  ∀ A : Set M, #A ≤ ℵ₀ → #(RealizedOneTypesOver (L := L) A) ≤ ℵ₀

theorem not_omegaStable_exists_alephOne_typeFamily {T : L.Theory}
    (hω : ¬ OmegaStable T) :
    ∃ (N : Theory.ModelType.{u, v, max u v} T) (A : Set N),
      #A ≤ ℵ₀ ∧
        Nonempty ((Cardinal.aleph.{max u v} 1).out ↪ TypeOver (L := L) A (Fin 1)) := by
  rw [OmegaStable] at hω
  push Not at hω
  obtain ⟨N, A, hA, htypes⟩ := hω
  have halephOne : ℵ₁ ≤ #(TypeOver (L := L) A (Fin 1)) :=
    Cardinal.aleph_one_le_iff.mpr htypes
  rw [← Cardinal.mk_out (Cardinal.aleph.{max u v} 1)] at halephOne
  exact ⟨N, A, hA, (Cardinal.le_def _ _).mp halephOne⟩

namespace Rich

abbrev AlephOneIndex : Type := (Cardinal.aleph.{0} 1).out

abbrev ConstantIndex (κ : Cardinal.{0}) : Type := AlephOneIndex ⊕ κ.out

variable {L : Language.{0, 0}} {T : L.Theory}
variable {N : Theory.ModelType.{0, 0, 0} T} (A : Set N)

def typeWitnessMap (i : AlephOneIndex) :
    L[[A]][[Fin 1]] →ᴸ L[[A]][[AlephOneIndex]] :=
  L[[A]].lhomWithConstantsMap fun _ => i

def typeWitnessTheory (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) :
    L[[A]][[AlephOneIndex]].Theory :=
  ⋃ i, (typeWitnessMap A i).onTheory (types i : L[[A]][[Fin 1]].Theory)

def sizeConstantSet (κ : Cardinal.{0}) : Set (ConstantIndex κ) :=
  Set.range Sum.inr

def nestedExpansionTheory (κ : Cardinal.{0})
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) :
    L[[A]][[AlephOneIndex]][[κ.out]].Theory :=
  (L[[A]][[AlephOneIndex]].lhomWithConstants κ.out).onTheory (typeWitnessTheory A types) ∪
    L[[A]][[AlephOneIndex]].distinctConstantsTheory Set.univ

def expansionTheory (κ : Cardinal.{0})
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) :
    L[[A]][[ConstantIndex κ]].Theory :=
  (Transport.mergeConstants L[[A]] AlephOneIndex κ.out).toLHom.onTheory
    (nestedExpansionTheory A κ types)

theorem exists_realize_finite_type_fragment
    (p : TypeOver (L := L) A (Fin 1))
    (formulas : Finset L[[A]][[Fin 1]].Sentence)
    (hformulas : (formulas : Set L[[A]][[Fin 1]].Sentence) ⊆ p) :
    ∃ tuple : Fin 1 → N,
      letI : (constantsOn (Fin 1)).Structure N := constantsOn.structure tuple
      ∀ φ ∈ formulas, N ⊨ φ := by
  classical
  let conjunction := formulas.toList.foldr (· ⊓ ·) ⊤
  have hconjunction : conjunction ∈ p :=
    Theory.CompleteType.toList_foldr_inf_mem.mpr hformulas
  obtain ⟨P, tuple, htuple⟩ := exists_model_realizing p
  haveI : P ⊨ TheoryOver (L := L) A := P.is_model
  have hPconjunction :
      letI : (constantsOn (Fin 1)).Structure P := constantsOn.structure tuple
      P ⊨ conjunction := by
    rw [← mem_typeOf_iff_realize_sentence (T := TheoryOver (L := L) A) tuple,
      htuple]
    exact hconjunction
  have hPexists :
      P ⊨ (Formula.equivSentence.symm conjunction).exClosure := by
    rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure]
    exact ⟨tuple, by simpa using hPconjunction⟩
  have hNexists :
      N ⊨ (Formula.equivSentence.symm conjunction).exClosure :=
    (theoryOver_realize_iff A P _).mp hPexists
  rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure] at hNexists
  obtain ⟨tuple, htuple⟩ := hNexists
  refine ⟨tuple, ?_⟩
  have hNconjunction :
      letI : (constantsOn (Fin 1)).Structure N := constantsOn.structure tuple
      N ⊨ conjunction := by
    simpa using htuple
  simpa [conjunction, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_foldr_inf] using hNconjunction

theorem typeWitnessTheory_isSatisfiable
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) :
    (typeWitnessTheory A types).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro fragment hfragment
  have hwitness (θ : fragment) :
      ∃ (i : AlephOneIndex) (φ : L[[A]][[Fin 1]].Sentence),
        φ ∈ types i ∧ (typeWitnessMap A i).onSentence φ = θ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hfragment θ.property)
    rw [LHom.mem_onTheory] at hi
    obtain ⟨φ, hφ, hmap⟩ := hi
    exact ⟨i, φ, hφ, hmap⟩
  choose witnessIndex witnessFormula witnessFormula_mem witnessFormula_map using hwitness
  let sourceFormulas (i : AlephOneIndex) : Finset L[[A]][[Fin 1]].Sentence :=
    (Finset.univ.filter fun θ : fragment => witnessIndex θ = i).image witnessFormula
  have hsourceFormulas (i : AlephOneIndex) :
      (sourceFormulas i : Set L[[A]][[Fin 1]].Sentence) ⊆ types i := by
    intro φ hφ
    rw [Finset.mem_coe, Finset.mem_image] at hφ
    obtain ⟨θ, hθ, rfl⟩ := hφ
    rw [Finset.mem_filter] at hθ
    simpa [hθ.2] using witnessFormula_mem θ
  have hexists (i : AlephOneIndex) :
      ∃ tuple : Fin 1 → N,
        letI : (constantsOn (Fin 1)).Structure N := constantsOn.structure tuple
        ∀ φ ∈ sourceFormulas i, N ⊨ φ :=
    exists_realize_finite_type_fragment A (types i) (sourceFormulas i) (hsourceFormulas i)
  choose realization realization_models using hexists
  let values : AlephOneIndex → N := fun i => realization i 0
  letI : (constantsOn AlephOneIndex).Structure N := constantsOn.structure values
  have hmodel : N ⊨ (fragment : L[[A]][[AlephOneIndex]].Theory) := by
    rw [Theory.model_iff]
    intro θ hθ
    let element : fragment := ⟨θ, hθ⟩
    let i := witnessIndex element
    let φ := witnessFormula element
    have hφmem : φ ∈ sourceFormulas i := by
      apply Finset.mem_image.mpr
      refine ⟨element, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hφrealize :
        letI : (constantsOn (Fin 1)).Structure N := constantsOn.structure (realization i)
        N ⊨ φ := realization_models i φ hφmem
    have hvalues : values ∘ (fun _ : Fin 1 => i) = realization i := by
      funext index
      fin_cases index
      rfl
    have hsourceRealize :
        letI : (constantsOn (Fin 1)).Structure N :=
          constantsOn.structure (values ∘ fun _ : Fin 1 => i)
        N ⊨ φ := by
      rw [hvalues]
      exact hφrealize
    change N ⊨ (element : L[[A]][[AlephOneIndex]].Sentence)
    rw [← witnessFormula_map element]
    exact (realize_lhomWithConstantsMap (fun _ : Fin 1 => i) values φ).2
      hsourceRealize
  haveI : N ⊨ (fragment : L[[A]][[AlephOneIndex]].Theory) := hmodel
  exact Theory.Model.isSatisfiable N

theorem namedBaseTheory_subset_typeWitnessTheory
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) :
    (L[[A]].lhomWithConstants AlephOneIndex).onTheory (TheoryOver (L := L) A) ⊆
      typeWitnessTheory A types := by
  classical
  letI : Nonempty AlephOneIndex :=
    Cardinal.nonempty_out (Cardinal.aleph_pos 1).ne'
  intro θ hθ
  rw [LHom.mem_onTheory] at hθ
  obtain ⟨ψ, hψ, rfl⟩ := hθ
  let i : AlephOneIndex := Classical.choice inferInstance
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [LHom.mem_onTheory]
  refine ⟨(L[[A]].lhomWithConstants (Fin 1)).onSentence ψ, ?_, ?_⟩
  · exact (types i).subset ⟨ψ, hψ, rfl⟩
  · rw [← Transport.comp_onSentence]
    change ((L[[A]].lhomWithConstantsMap fun _ : Fin 1 => i).comp LHom.sumInl).onSentence ψ =
      (L[[A]].lhomWithConstants AlephOneIndex).onSentence ψ
    rw [LHom.map_constants_comp_sumInl]

noncomputable def typeWitnessParameterModel
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1))
    (P : Theory.ModelType.{0, 0, 0} (typeWitnessTheory A types)) :
    Theory.ModelType.{0, 0, 0} (TheoryOver (L := L) A) :=
  let namedBaseModel : Theory.ModelType.{0, 0, 0}
      ((L[[A]].lhomWithConstants AlephOneIndex).onTheory (TheoryOver (L := L) A)) :=
    (P.is_model.mono (namedBaseTheory_subset_typeWitnessTheory A types)).bundled
  namedBaseModel.reduct (L[[A]].lhomWithConstants AlephOneIndex)

theorem typeWitness_realized
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1))
    (P : Theory.ModelType.{0, 0, 0} (typeWitnessTheory A types))
    (i : AlephOneIndex) :
    types i ∈ (TheoryOver (L := L) A).realizedTypes
      (typeWitnessParameterModel A types P) (Fin 1) := by
  classical
  let Q := typeWitnessParameterModel A types P
  let original : L[[A]][[AlephOneIndex]].Structure P := P.struc
  let base : L[[A]].Structure P :=
    @LHom.reduct L[[A]] L[[A]][[AlephOneIndex]]
      (L[[A]].lhomWithConstants AlephOneIndex) P original
  let targetValues : AlephOneIndex → P := fun j =>
    @Structure.funMap L[[A]][[AlephOneIndex]] P original 0 (Sum.inr j) default
  let targetConstants : (constantsOn AlephOneIndex).Structure P :=
    constantsOn.structure targetValues
  let tuple : Fin 1 → P := fun _ =>
    @Structure.funMap L[[A]][[AlephOneIndex]] P original 0 (Sum.inr i) default
  let sourceConstants : (constantsOn (Fin 1)).Structure P := constantsOn.structure tuple
  let source : L[[A]][[Fin 1]].Structure P :=
    @sumStructure L[[A]] (constantsOn (Fin 1)) P base sourceConstants
  let generatedTarget : L[[A]][[AlephOneIndex]].Structure P :=
    @sumStructure L[[A]] (constantsOn AlephOneIndex) P base targetConstants
  have hgenerated : generatedTarget = original := by
    apply Structure.ext
    · funext n function
      rcases function with function | index
      · rfl
      · cases n with
        | zero =>
            funext arguments
            change targetValues index =
              @Structure.funMap L[[A]][[AlephOneIndex]] P original 0
                (Sum.inr index) arguments
            rw [Unique.eq_default arguments]
        | succ n => exact isEmptyElim index
    · funext n relation
      rcases relation with relation | index
      · rfl
      · exact isEmptyElim index
  have hsubset : (types i : Set L[[A]][[Fin 1]].Sentence) ⊆
      (TheoryOver (L := L) A).typeOf (show Fin 1 → Q from tuple) := by
    intro φ hφ
    have hmapped : (typeWitnessMap A i).onSentence φ ∈ typeWitnessTheory A types := by
      apply Set.mem_iUnion.mpr
      exact ⟨i, ⟨φ, hφ, rfl⟩⟩
    have htargetOriginal :
        @Sentence.Realize L[[A]][[AlephOneIndex]] P original
          ((typeWitnessMap A i).onSentence φ) :=
      P.is_model.realize_of_mem _ hmapped
    have htargetGenerated :
        @Sentence.Realize L[[A]][[AlephOneIndex]] P generatedTarget
          ((typeWitnessMap A i).onSentence φ) := by
      rw [hgenerated]
      exact htargetOriginal
    letI : L[[A]].Structure P := base
    letI : (constantsOn (Fin 1)).Structure P := sourceConstants
    letI : (constantsOn AlephOneIndex).Structure P := targetConstants
    letI : L[[A]][[Fin 1]].Structure P := source
    letI : L[[A]][[AlephOneIndex]].Structure P := generatedTarget
    letI : (LHom.constantsOnMap fun _ : Fin 1 => i).IsExpansionOn P :=
      constantsOnMap_isExpansionOn (by
        funext index
        fin_cases index
        rfl)
    letI : (typeWitnessMap A i).IsExpansionOn P :=
      LHom.sumMap_isExpansionOn _ _ P
    have hsource : P ⊨ φ :=
      (Transport.realize_onSentence (typeWitnessMap A i) φ).mp htargetGenerated
    apply (mem_typeOf_iff_realize_sentence
      (T := TheoryOver (L := L) A) (show Fin 1 → Q from tuple) φ).mpr
    exact hsource
  refine ⟨(show Fin 1 → Q from tuple), ?_⟩
  apply SetLike.ext
  intro φ
  constructor
  · intro hφ
    by_contra hnot
    have hnmem : ∼φ ∈ types i := (types i).not_mem_iff φ |>.mpr hnot
    exact Theory.CompleteType.false_of_mem_of_not_mem
      ((TheoryOver (L := L) A).typeOf (show Fin 1 → Q from tuple)).isMaximal.1
      hφ (hsubset hnmem)
  · exact fun hφ => hsubset hφ

theorem theory_image_subset_theoryOver :
    (L.lhomWithConstants A).onTheory T ⊆ TheoryOver (L := L) A := by
  have hmodel : N ⊨ (L.lhomWithConstants A).onTheory T :=
    (LHom.onTheory_model (L.lhomWithConstants A) T).mpr N.is_model
  exact fun _ hθ => mem_completeTheory.mpr ((Theory.model_iff _).mp hmodel _ hθ)

noncomputable def typeWitnessModelReduct
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1))
    (P : Theory.ModelType.{0, 0, 0} (typeWitnessTheory A types)) :
    Theory.ModelType.{0, 0, 0} T :=
  let parameterModel := typeWitnessParameterModel A types P
  let theoryImageModel : Theory.ModelType.{0, 0, 0}
      ((L.lhomWithConstants A).onTheory T) :=
    (parameterModel.is_model.mono (theory_image_subset_theoryOver A)).bundled
  theoryImageModel.reduct (L.lhomWithConstants A)

theorem expansionTheory_isSatisfiable
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T, Infinite M)
    (κ : Cardinal.{0})
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) :
    (expansionTheory A κ types).IsSatisfiable := by
  obtain ⟨P⟩ := typeWitnessTheory_isSatisfiable A types
  let reduct := typeWitnessModelReduct A types P
  letI : Infinite P := by
    change Infinite reduct
    exact hInf reduct
  have hnested : (nestedExpansionTheory A κ types).IsSatisfiable := by
    simpa [nestedExpansionTheory] using
      Theory.isSatisfiable_union_distinctConstantsTheory_of_infinite
        (typeWitnessTheory A types) (Set.univ : Set κ.out) P
  exact (Theory.isSatisfiable_onTheory_iff
    (Transport.toLHom_injective (Transport.mergeConstants L[[A]] AlephOneIndex κ.out))).mpr
      hnested

theorem expansionLanguage_card_le (hL : L.card ≤ ℵ₀) (hA : #A ≤ ℵ₀)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    L[[A]][[ConstantIndex κ]].card ≤ κ := by
  have halephOne : ℵ₁ ≤ κ := Cardinal.aleph_one_le_iff.mpr hκ
  calc
    L[[A]][[ConstantIndex κ]].card = (L.card + #A) + (ℵ₁ + κ) := by
      simp only [Language.card_withConstants, Cardinal.lift_id, Cardinal.mk_sum,
        Cardinal.mk_out]
    _ ≤ (ℵ₀ + ℵ₀) + (κ + κ) :=
      add_le_add (add_le_add hL hA) (add_le_add halephOne le_rfl)
    _ = κ := by
      rw [Cardinal.add_eq_left le_rfl le_rfl]
      rw [Cardinal.add_eq_left hκ.le le_rfl]
      exact Cardinal.add_eq_right hκ.le hκ.le

noncomputable def expansionTypeWitnessModel
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) (κ : Cardinal.{0})
    (P : Theory.ModelType.{0, 0, 0} (expansionTheory A κ types)) :
    Theory.ModelType.{0, 0, 0} (typeWitnessTheory A types) := by
  let flattenedModel : Theory.ModelType.{0, 0, 0}
      ((Transport.mergeConstants L[[A]] AlephOneIndex κ.out).toLHom.onTheory
        (nestedExpansionTheory A κ types)) := by
    simpa [expansionTheory] using P
  let nestedModel := flattenedModel.reduct
    (Transport.mergeConstants L[[A]] AlephOneIndex κ.out).toLHom
  let mappedWitnessModel : Theory.ModelType.{0, 0, 0}
      ((L[[A]][[AlephOneIndex]].lhomWithConstants κ.out).onTheory
        (typeWitnessTheory A types)) :=
    (nestedModel.is_model.mono Set.subset_union_left).bundled
  exact mappedWitnessModel.reduct
    (L[[A]][[AlephOneIndex]].lhomWithConstants κ.out)

noncomputable def expansionModelReduct
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) (κ : Cardinal.{0})
    (P : Theory.ModelType.{0, 0, 0} (expansionTheory A κ types)) :
    Theory.ModelType.{0, 0, 0} T :=
  typeWitnessModelReduct A types (expansionTypeWitnessModel A types κ P)

theorem exists_expansionModel_card_eq (hL : L.card ≤ ℵ₀)
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T, Infinite M)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hA : #A ≤ ℵ₀)
    (types : AlephOneIndex → TypeOver (L := L) A (Fin 1)) :
    ∃ P : Theory.ModelType.{0, 0, 0} (expansionTheory A κ types), #P = κ := by
  obtain ⟨P⟩ := expansionTheory_isSatisfiable A hInf κ types
  let reduct := expansionModelReduct A types κ P
  letI : Infinite P := by
    change Infinite reduct
    exact hInf reduct
  exact Theory.exists_model_card_eq ⟨P, inferInstance⟩ κ hκ.le
    (by simpa using expansionLanguage_card_le A hL hA hκ)

theorem exists_typeRichModel_of_typeFamily (hL : L.card ≤ ℵ₀)
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T, Infinite M)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hA : #A ≤ ℵ₀)
    (types : AlephOneIndex ↪ TypeOver (L := L) A (Fin 1)) :
    ∃ R : Theory.ModelType.{0, 0, 0} T, #R = κ ∧ IsTypeRichModel L R := by
  classical
  obtain ⟨P, hPcard⟩ := exists_expansionModel_card_eq A hL hInf hκ hA types
  let W := expansionTypeWitnessModel A (fun i => types i) κ P
  let Q := typeWitnessParameterModel A (fun i => types i) W
  let R := expansionModelReduct A (fun i => types i) κ P
  let B : Set R := Set.range (parameterValue (L := L) : A → Q)
  let e : ParameterEquiv (L := L) A B := ModelType.parameterEquiv Q
  let mapped := e.mapModel Q
  let natural : L[[B]].Structure R :=
    @Language.withConstantsStructure L R R.struc B
      (constantsOn.structure ((↑) : B → R))
  have hbase :
      @LHom.reduct L L[[B]] (L.lhomWithConstants B) mapped mapped.struc = R.struc := by
    exact e.symm.comapModel_reduct_struc Q
  have hstructure : mapped.struc = natural := by
    apply Structure.ext
    · funext n function arguments
      rcases function with function | parameter
      · change @Structure.funMap L R
          (@LHom.reduct L L[[B]] (L.lhomWithConstants B) mapped mapped.struc)
            n function arguments = @Structure.funMap L R R.struc n function arguments
        rw [hbase]
      · cases n with
        | zero =>
            change B at parameter
            rw [Unique.eq_default arguments]
            change parameterValue (L := L) (P := mapped) parameter = parameter.1
            rw [e.mapModel_parameterValue]
            calc
              (show R from parameterValue (L := L) (P := Q) (e.toEquiv.symm parameter)) =
                  (e.toEquiv (e.toEquiv.symm parameter)).1 := by
                rfl
              _ = parameter.1 := congrArg Subtype.val (e.toEquiv.apply_symm_apply parameter)
        | succ n => exact isEmptyElim parameter
    · funext n relation arguments
      rcases relation with relation | parameter
      · change @Structure.RelMap L R
          (@LHom.reduct L L[[B]] (L.lhomWithConstants B) mapped mapped.struc)
            n relation arguments = @Structure.RelMap L R R.struc n relation arguments
        rw [hbase]
      · exact isEmptyElim parameter
  have hB : #B ≤ ℵ₀ := Cardinal.mk_range_le.trans hA
  have hrealized (i : AlephOneIndex) :
      e.typeEquiv (Fin 1) (types i) ∈ RealizedOneTypesOver (L := L) B := by
    obtain ⟨tuple, htuple⟩ := typeWitness_realized A (fun i => types i) W i
    refine ⟨(show Fin 1 → R from tuple), ?_⟩
    have hmappedType :
        e.typeEquiv (Fin 1) ((TheoryOver (L := L) A).typeOf tuple) =
          (TheoryOver (L := L) B).typeOf (show Fin 1 → mapped from tuple) :=
      e.typeEquiv_typeOf Q tuple
    rw [htuple] at hmappedType
    have hnaturalType :
        (TheoryOver (L := L) B).typeOf (show Fin 1 → mapped from tuple) =
          typeOverOf (L := L) B (show Fin 1 → R from tuple) := by
      exact typeOf_eq_of_structure_eq mapped.struc natural hstructure R.nonempty'
        mapped.is_model (inferInstance : R ⊨ TheoryOver (L := L) B) tuple
    exact (hmappedType.trans hnaturalType).symm
  let realizedEmbedding : AlephOneIndex ↪ RealizedOneTypesOver (L := L) B :=
    { toFun := fun i => ⟨e.typeEquiv (Fin 1) (types i), hrealized i⟩
      inj' := fun i j hij => types.injective ((e.typeEquiv (Fin 1)).injective
        (congrArg Subtype.val hij)) }
  have halephOne : ℵ₁ ≤ #(RealizedOneTypesOver (L := L) B) := by
    rw [← Cardinal.mk_out (Cardinal.aleph.{0} 1)]
    exact Cardinal.mk_le_of_injective realizedEmbedding.injective
  refine ⟨R, ?_, B, hB, Cardinal.aleph_one_le_iff.mp halephOne⟩
  exact hPcard

theorem not_omegaStable_exists_typeRichModel (hL : L.card ≤ ℵ₀)
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T, Infinite M)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hω : ¬OmegaStable T) :
    ∃ R : Theory.ModelType.{0, 0, 0} T, #R = κ ∧ IsTypeRichModel L R := by
  obtain ⟨N, A, hA, ⟨types⟩⟩ := not_omegaStable_exists_alephOne_typeFamily hω
  exact exists_typeRichModel_of_typeFamily A hL hInf hκ hA types

end Rich

namespace Sparse

universe u' v' w'

/-- A sequence is order-indiscernible when tuples of the same weak order type satisfy the same
formulas. -/
def OrderIndiscernible {I : Type u'} [LT I] {L' : Language.{u, v}}
    {M' : Type w'} [L'.Structure M'] (sequence : I → M') : Prop :=
  ∀ (n : ℕ) (φ : L'.Formula (Fin n)) (a b : Fin n → I),
    SameOrderType a b → (φ.Realize (sequence ∘ a) ↔ φ.Realize (sequence ∘ b))

/-- The one-step Skolem expansion language used for the EM hull. -/
abbrev SkolemLanguage (L' : Language.{u, v}) := L'.sum L'.skolem₁

section SkolemExpansion

variable {L' : Language.{u, v}} {M' : Type w'} [Nonempty M'] [L'.Structure M']

/-- The canonical one-step Skolem expansion of an `L'`-structure. -/
@[reducible]
noncomputable def skolemExpansionStructure : (SkolemLanguage L').Structure M' :=
  @Language.sumStructure L' L'.skolem₁ M' inferInstance Language.skolem₁Structure

theorem skolemExpansion_reduct :
    @LHom.reduct L' (SkolemLanguage L') LHom.sumInl M' skolemExpansionStructure =
      (inferInstance : L'.Structure M') := by
  rfl

end SkolemExpansion

section EMTheory

variable {L' : Language.{u, v}} {I : Type u'} [LinearOrder I]

/-- Substitute an index tuple for every free variable of a formula and close the result into a
sentence in the language with constants for the index order. -/
def instantiateAt {n : ℕ} (φ : (SkolemLanguage L').Formula (Fin n))
    (indices : Fin n → I) : (SkolemLanguage L')[[I]].Sentence :=
  show (SkolemLanguage L')[[I]].Formula Empty from
    ((SkolemLanguage L').lhomWithConstants I).onFormula φ |>.subst
      fun i => Constants.term ((SkolemLanguage L').con (indices i))

/-- The sentence asserting that two indexed tuples agree on a formula. -/
def indiscernibilitySentence {n : ℕ} (φ : (SkolemLanguage L').Formula (Fin n))
    (a b : Fin n → I) : (SkolemLanguage L')[[I]].Sentence :=
  (instantiateAt φ a).iff (instantiateAt φ b)

omit [LinearOrder I] in
theorem realize_instantiateAt {M' : Type w'} [Nonempty M']
    [(SkolemLanguage L').Structure M'] (values : I → M') {n : ℕ}
    (φ : (SkolemLanguage L').Formula (Fin n)) (indices : Fin n → I) :
    letI : (constantsOn I).Structure M' := constantsOn.structure values
    M' ⊨ instantiateAt φ indices ↔ φ.Realize (values ∘ indices) := by
  letI : (constantsOn I).Structure M' := constantsOn.structure values
  change BoundedFormula.Realize
      (((SkolemLanguage L').lhomWithConstants I).onFormula φ |>.subst
        fun i => Constants.term ((SkolemLanguage L').con (indices i)))
      (default : Empty → M') default ↔ _
  rw [BoundedFormula.realize_subst]
  change Formula.Realize (((SkolemLanguage L').lhomWithConstants I).onFormula φ)
      (fun a => Term.realize default ((SkolemLanguage L').con (indices a)).term) ↔ _
  rw [LHom.realize_onFormula]
  rfl

omit [LinearOrder I] in
theorem realize_indiscernibilitySentence {M' : Type w'} [Nonempty M']
    [(SkolemLanguage L').Structure M'] (values : I → M') {n : ℕ}
    (φ : (SkolemLanguage L').Formula (Fin n)) (a b : Fin n → I) :
    letI : (constantsOn I).Structure M' := constantsOn.structure values
    M' ⊨ indiscernibilitySentence φ a b ↔
      (φ.Realize (values ∘ a) ↔ φ.Realize (values ∘ b)) := by
  letI : (constantsOn I).Structure M' := constantsOn.structure values
  rw [indiscernibilitySentence, Sentence.realize_iff,
    realize_instantiateAt, realize_instantiateAt]

end EMTheory

section SkolemTheory

variable {L' : Language.{u, v}} {T' : L'.Theory}

/-- The complete theory of the canonical one-step Skolem expansion of a fixed model. -/
noncomputable def skolemTheory (M' : Theory.ModelType.{u, v, w'} T') :
    (SkolemLanguage L').Theory := by
  letI : (SkolemLanguage L').Structure M' := skolemExpansionStructure
  exact (SkolemLanguage L').completeTheory M'

theorem onTheory_subset_skolemTheory (M' : Theory.ModelType.{u, v, w'} T') :
    LHom.sumInl.onTheory T' ⊆ skolemTheory M' := by
  intro θ hθ
  rw [LHom.mem_onTheory] at hθ
  obtain ⟨φ, hφ, rfl⟩ := hθ
  unfold skolemTheory
  rw [mem_completeTheory]
  letI : (SkolemLanguage L').Structure M' := skolemExpansionStructure
  exact (Transport.realize_onSentence LHom.sumInl φ).mpr
    ((Theory.model_iff T').mp M'.is_model φ hφ)

theorem skolemExpansion_models_skolemTheory
    (M' : Theory.ModelType.{u, v, w'} T') :
    letI : (SkolemLanguage L').Structure M' := skolemExpansionStructure
    M' ⊨ skolemTheory M' := by
  letI : (SkolemLanguage L').Structure M' := skolemExpansionStructure
  rw [Theory.model_iff]
  intro θ hθ
  unfold skolemTheory at hθ
  exact hθ

/-- Reduct of a model of the fixed complete Skolem theory to a model of the original theory. -/
noncomputable def skolemTheoryReduct (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max u v, v, w'} (skolemTheory M')) :
    Theory.ModelType.{u, v, w'} T' :=
  let mapped : Theory.ModelType.{max u v, v, w'} (LHom.sumInl.onTheory T') :=
    (P.is_model.mono (onTheory_subset_skolemTheory M')).bundled
  mapped.reduct LHom.sumInl

end SkolemTheory

section SkolemAxioms

def skolemOriginalFormula (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) :
    (SkolemLanguage L).Formula (Fin (n+1)) :=
  LHom.sumInl.onFormula (φ.toFormula.relabel (Equiv.emptySum Empty (Fin (n+1))))

def skolemFunction (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) :
    (SkolemLanguage L).Functions n :=
  LHom.sumInr.onFunction φ

def skolemWitnessTerm (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) :
    (SkolemLanguage L).Term (Fin (n+1)) :=
  .func (skolemFunction n φ) (fun i => .var i.castSucc)

def skolemChosenFormula (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) :
    (SkolemLanguage L).Formula (Fin (n+1)) :=
  (skolemOriginalFormula n φ).subst
    (Fin.lastCases (skolemWitnessTerm n φ) (fun i => .var i.castSucc))

noncomputable def skolemCounterexampleSentence (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) :
    (SkolemLanguage L).Sentence :=
  ((skolemOriginalFormula n φ) ⊓ (skolemChosenFormula n φ).not).exClosure

variable {M : Type w} [Nonempty M] [(SkolemLanguage L).Structure M]

local instance : L.Structure M :=
  @LHom.reduct L (SkolemLanguage L) LHom.sumInl M inferInstance

 omit [Nonempty M] in
 theorem realize_skolemOriginalFormula (n : ℕ) (φ : L.BoundedFormula Empty (n+1))
    (valuation : Fin (n+1) → M) :
    (skolemOriginalFormula n φ).Realize valuation ↔ φ.Realize default valuation := by
  rw [skolemOriginalFormula, LHom.realize_onFormula, Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  have hfree : ((valuation ∘ (Equiv.emptySum Empty (Fin (n + 1)))) ∘ Sum.inl) =
      (default : Empty → M) := Subsingleton.elim _ _
  have hbound : ((valuation ∘ (Equiv.emptySum Empty (Fin (n + 1)))) ∘ Sum.inr) =
      valuation := by
    funext i
    simp
  rw [hfree, hbound]

 omit [Nonempty M] in
 theorem realize_skolemWitnessTerm (n : ℕ) (φ : L.BoundedFormula Empty (n+1))
    (valuation : Fin (n+1) → M) :
    (skolemWitnessTerm n φ).realize valuation =
      Structure.funMap (skolemFunction n φ) (fun i => valuation i.castSucc) := by
  rfl

 omit [Nonempty M] in
 theorem realize_skolemChosenFormula (n : ℕ) (φ : L.BoundedFormula Empty (n+1))
    (valuation : Fin (n+1) → M) :
    (skolemChosenFormula n φ).Realize valuation ↔
      φ.Realize default (Fin.snoc (fun i => valuation i.castSucc)
        (Structure.funMap (skolemFunction n φ) (fun i => valuation i.castSucc))) := by
  rw [skolemChosenFormula, Formula.Realize, BoundedFormula.realize_subst]
  change (skolemOriginalFormula n φ).Realize _ ↔ _
  rw [realize_skolemOriginalFormula]
  have hvaluation :
      (fun a => Term.realize valuation
        (Fin.lastCases (skolemWitnessTerm n φ) (fun i => .var i.castSucc) a)) =
      Fin.snoc (fun i => valuation i.castSucc)
        (Structure.funMap (skolemFunction n φ) (fun i => valuation i.castSucc)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.lastCases_last, Fin.snoc_last]
      exact realize_skolemWitnessTerm n φ valuation
    · rw [Fin.lastCases_castSucc, Fin.snoc_castSucc, Term.realize_var]
  rw [hvaluation]


 theorem canonical_not_realize_skolemCounterexample {M : Type w} [Nonempty M] [L.Structure M]
    (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) :
    letI : (SkolemLanguage L).Structure M := skolemExpansionStructure
    ¬M ⊨ skolemCounterexampleSentence n φ := by
  letI : (SkolemLanguage L).Structure M := skolemExpansionStructure
  rw [skolemCounterexampleSentence, Formula.realize_exClosure]
  rintro ⟨restricted, hrestricted⟩
  let valuation : Fin (n + 1) → M := fun i =>
    if hi : i ∈ ((skolemOriginalFormula n φ) ⊓
      (skolemChosenFormula n φ).not).freeVarFinset then restricted ⟨i, hi⟩
    else Classical.arbitrary M
  have hcounterexample :
      ((skolemOriginalFormula n φ) ⊓ (skolemChosenFormula n φ).not).Realize valuation :=
    (BoundedFormula.realize_restrictFreeVar valuation (by grind)).mp hrestricted
  rw [Formula.realize_inf, Formula.realize_not] at hcounterexample
  have horiginal : φ.Realize default valuation :=
    (realize_skolemOriginalFormula n φ valuation).mp hcounterexample.1
  have hexists : ∃ a : M,
      φ.Realize default (Fin.snoc (fun i => valuation i.castSucc) a) := by
    refine ⟨valuation (Fin.last n), ?_⟩
    have hvaluation :
        Fin.snoc (fun i => valuation i.castSucc) (valuation (Fin.last n)) = valuation := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
    rw [hvaluation]
    exact horiginal
  have hchosen : (skolemChosenFormula n φ).Realize valuation := by
    rw [realize_skolemChosenFormula]
    exact Classical.epsilon_spec hexists
  exact hcounterexample.2 hchosen

 theorem skolemCounterexample_not_mem {T : L.Theory}
    (M : Theory.ModelType.{u, v, w} T) (n : ℕ)
    (φ : L.BoundedFormula Empty (n+1)) :
    (skolemCounterexampleSentence n φ).not ∈ skolemTheory M := by
  unfold skolemTheory
  rw [mem_completeTheory, Sentence.realize_not]
  exact canonical_not_realize_skolemCounterexample n φ

 theorem skolemFunction_witness {T : L.Theory}
    (M : Theory.ModelType.{u, v, w} T)
    (P : Theory.ModelType.{max u v, v, w} (skolemTheory M))
    (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (parameters : Fin n → P)
    (witness : P) (h : φ.Realize default (Fin.snoc parameters witness)) :
    φ.Realize default (Fin.snoc parameters
      (Structure.funMap (skolemFunction n φ) parameters)) := by
  let sentence := skolemCounterexampleSentence n φ
  have hnot : P ⊨ sentence.not :=
    (Theory.model_iff (skolemTheory M)).mp P.is_model _
      (skolemCounterexample_not_mem M n φ)
  by_contra hchosen
  have hcounterexampleFormula :
      ((skolemOriginalFormula n φ) ⊓ (skolemChosenFormula n φ).not).Realize
        (Fin.snoc parameters witness) := by
    rw [Formula.realize_inf, Formula.realize_not,
      realize_skolemOriginalFormula, realize_skolemChosenFormula]
    constructor
    · exact h
    · simpa only [Fin.snoc_castSucc] using hchosen
  have hcounterexample : P ⊨ sentence := by
    change P ⊨ skolemCounterexampleSentence n φ
    rw [skolemCounterexampleSentence, Formula.realize_exClosure]
    let valuation : Fin (n + 1) → P :=
      @Fin.snoc n (fun _ : Fin (n + 1) => P) parameters witness
    refine ⟨fun i => valuation i, ?_⟩
    exact (BoundedFormula.realize_restrictFreeVar valuation (by grind)).mpr
      hcounterexampleFormula
  rw [Sentence.realize_not] at hnot
  exact hnot hcounterexample

 theorem skolemTheory_reduct_isElementary {T : L.Theory}
    (M : Theory.ModelType.{u, v, w} T)
    (P : Theory.ModelType.{max u v, v, w} (skolemTheory M))
    (S : (SkolemLanguage L).Substructure P) :
    (LHom.sumInl.substructureReduct S).IsElementary := by
  apply (LHom.sumInl.substructureReduct S).isElementary_of_exists
  intro n φ parameters witness h
  let function : (SkolemLanguage L).Functions n := skolemFunction n φ
  use ⟨Structure.funMap function ((↑) ∘ parameters), ?_⟩
  · exact skolemFunction_witness M P n φ (Subtype.val ∘ parameters) witness h
  · apply S.fun_mem function (fun i => (parameters i : P))
    intro i
    exact (parameters i).2

noncomputable def elementarySkolemTheoryReduct {T : L.Theory}
    (M : Theory.ModelType.{u, v, w} T)
    (P : Theory.ModelType.{max u v, v, w} (skolemTheory M))
    (S : (SkolemLanguage L).Substructure P) : L.ElementarySubstructure P :=
  ⟨LHom.sumInl.substructureReduct S, skolemTheory_reduct_isElementary M P S⟩

end SkolemAxioms


section EMTheoryDefinition

variable {L' : Language.{u, v}} {T' : L'.Theory}
variable {I : Type u'} [LinearOrder I]

/-- The full formula-equivalence scheme for order indiscernibles indexed by `I`. -/
def indiscernibilityTheory : (SkolemLanguage L')[[I]].Theory :=
  {θ | ∃ (n : ℕ) (φ : (SkolemLanguage L').Formula (Fin n))
      (a b : Fin n → I), SameOrderType a b ∧ indiscernibilitySentence φ a b = θ}

/-- The EM theory over a fixed complete Skolem expansion. -/
noncomputable def emTheory (M' : Theory.ModelType.{u, v, w'} T') :
    (SkolemLanguage L')[[I]].Theory :=
  ((SkolemLanguage L').lhomWithConstants I).onTheory (skolemTheory M') ∪
    (SkolemLanguage L').distinctConstantsTheory (Set.univ : Set I) ∪
    indiscernibilityTheory

/-- The values of the designated constants in an EM model. -/
def emSequence (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) : I → P :=
  fun i => @Structure.funMap (SkolemLanguage L')[[I]] P P.struc 0 (Sum.inr i) default

theorem emTheory_base_subset (M' : Theory.ModelType.{u, v, w'} T') :
    ((SkolemLanguage L').lhomWithConstants I).onTheory (skolemTheory M') ⊆ emTheory M' :=
  Set.Subset.trans Set.subset_union_left Set.subset_union_left

theorem emTheory_distinct_subset (M' : Theory.ModelType.{u, v, w'} T') :
    (SkolemLanguage L').distinctConstantsTheory (Set.univ : Set I) ⊆ emTheory M' :=
  Set.Subset.trans Set.subset_union_right Set.subset_union_left

theorem emTheory_indiscernibility_subset (M' : Theory.ModelType.{u, v, w'} T') :
    indiscernibilityTheory (L' := L') (I := I) ⊆ emTheory M' :=
  Set.subset_union_right

/-- A concrete presentation of one sentence in the EM theory. -/
inductive EMRequirement (M' : Theory.ModelType.{u, v, w'} T')
    (θ : (SkolemLanguage L')[[I]].Sentence) : Type max u v u' where
  | base
      (hθ : θ ∈ ((SkolemLanguage L').lhomWithConstants I).onTheory (skolemTheory M'))
  | distinct (i j : I) (hij : i ≠ j)
      (hθ : (((SkolemLanguage L').con i).term.equal
        ((SkolemLanguage L').con j).term).not = θ)
  | indiscernibility (n : ℕ) (φ : (SkolemLanguage L').Formula (Fin n))
      (a b : Fin n → I) (hab : SameOrderType a b)
      (hθ : indiscernibilitySentence φ a b = θ)

noncomputable def emRequirement (M' : Theory.ModelType.{u, v, w'} T')
    {θ : (SkolemLanguage L')[[I]].Sentence} (hθ : θ ∈ emTheory M') :
    EMRequirement M' θ := by
  classical
  change θ ∈
    (((SkolemLanguage L').lhomWithConstants I).onTheory (skolemTheory M') ∪
      (SkolemLanguage L').distinctConstantsTheory (Set.univ : Set I)) ∪
      indiscernibilityTheory at hθ
  apply Classical.choice
  rcases hθ with (hbase | hdistinct) | hindiscernibility
  · exact ⟨.base hbase⟩
  · rw [Language.distinctConstantsTheory] at hdistinct
    obtain ⟨⟨i, j⟩, hij, hsentence⟩ := hdistinct
    refine ⟨.distinct i j ?_ hsentence⟩
    simpa only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_diagonal_iff, not_false_eq_true] using hij
  · obtain ⟨n, φ, a, b, hab, hsentence⟩ := hindiscernibility
    exact ⟨.indiscernibility n φ a b hab hsentence⟩

/-- The finite set of order indices explicitly used by one EM requirement. -/
noncomputable def EMRequirement.support {M' : Theory.ModelType.{u, v, w'} T'}
    {θ : (SkolemLanguage L')[[I]].Sentence} : EMRequirement M' θ → Finset I
  | .base _ => ∅
  | .distinct i j _ _ => {i, j}
  | .indiscernibility _ _ a b _ _ =>
      Finset.univ.image a ∪ Finset.univ.image b

theorem EMRequirement.left_mem_support {M' : Theory.ModelType.{u, v, w'} T'}
    {θ : (SkolemLanguage L')[[I]].Sentence} {n : ℕ}
    {φ : (SkolemLanguage L').Formula (Fin n)} {a b : Fin n → I}
    {hab : SameOrderType a b} {hθ : indiscernibilitySentence φ a b = θ}
    (i : Fin n) :
    a i ∈ (EMRequirement.indiscernibility n φ a b hab hθ : EMRequirement M' θ).support := by
  classical
  simp [EMRequirement.support]

theorem EMRequirement.right_mem_support {M' : Theory.ModelType.{u, v, w'} T'}
    {θ : (SkolemLanguage L')[[I]].Sentence} {n : ℕ}
    {φ : (SkolemLanguage L').Formula (Fin n)} {a b : Fin n → I}
    {hab : SameOrderType a b} {hθ : indiscernibilitySentence φ a b = θ}
    (i : Fin n) :
    b i ∈ (EMRequirement.indiscernibility n φ a b hab hθ : EMRequirement M' θ).support := by
  classical
  simp [EMRequirement.support]

/-- The coordinate of a supported order index in the increasing enumeration of a finite support. -/
noncomputable def requirementPosition (support : Finset I) {i : I} (hi : i ∈ support) :
    Fin support.card :=
  (support.orderIsoOfFin rfl).symm ⟨i, hi⟩

theorem sameOrderType_requirementPosition (support : Finset I) {n : ℕ}
    {a b : Fin n → I} (hab : SameOrderType a b)
    (ha : ∀ i, a i ∈ support) (hb : ∀ i, b i ∈ support) :
    SameOrderType
      (fun i => requirementPosition support (ha i))
      (fun i => requirementPosition support (hb i)) := by
  intro i j
  simpa [requirementPosition] using hab i j

/-- Satisfaction of the nontrivial formula-comparison part of one EM requirement by a sampled
tuple enumerating a finite support. -/
noncomputable def EMRequirement.Holds {M' : Theory.ModelType.{u, v, u'} T'}
    {θ : (SkolemLanguage L')[[I]].Sentence} (requirement : EMRequirement M' θ)
    (support : Finset I) (sample : Fin support.card → M') : Prop :=
  match requirement with
  | .base _ => True
  | .distinct _ _ _ _ => True
  | .indiscernibility _ φ a b _ _ =>
      ∀ (ha : ∀ i, a i ∈ support) (hb : ∀ i, b i ∈ support),
        φ.Realize (sample ∘ fun i => requirementPosition support (ha i)) ↔
        φ.Realize (sample ∘ fun i => requirementPosition support (hb i))

theorem EMRequirement.eventually_holds {M' : Theory.ModelType.{u, v, u'} T'}
    {θ : (SkolemLanguage L')[[I]].Sentence} (requirement : EMRequirement M' θ)
    (support : Finset I) (hsub : requirement.support ⊆ support)
    (U : Ultrafilter M') :
    ∀ᶠ sample in fubiniPower U support.card, requirement.Holds support sample := by
  classical
  cases requirement with
  | base hθ => exact Filter.Eventually.of_forall fun _ => trivial
  | distinct i j hij hθ => exact Filter.Eventually.of_forall fun _ => trivial
  | indiscernibility n φ a b hab hθ =>
      let leftPosition : Fin n → Fin support.card := fun i => requirementPosition support
        (hsub (EMRequirement.left_mem_support (M' := M') (hab := hab) (hθ := hθ) i))
      let rightPosition : Fin n → Fin support.card := fun i => requirementPosition support
        (hsub (EMRequirement.right_mem_support (M' := M') (hab := hab) (hθ := hθ) i))
      have hpositions : SameOrderType leftPosition rightPosition :=
        sameOrderType_requirementPosition support hab
          (fun i => hsub (EMRequirement.left_mem_support
            (M' := M') (hab := hab) (hθ := hθ) i))
          (fun i => hsub (EMRequirement.right_mem_support
            (M' := M') (hab := hab) (hθ := hθ) i))
      let color : (Fin n → M') → ULift.{u'} Bool := fun tuple =>
        ULift.up (decide (φ.Realize tuple))
      have hevent := eventually_eq_of_sameOrderType U leftPosition rightPosition hpositions color
      filter_upwards [hevent] with sample hsample
      intro ha hb
      simpa [EMRequirement.Holds, leftPosition, rightPosition] using
        decide_eq_decide.mp (congrArg ULift.down hsample)

theorem emTheory_isFinitelySatisfiable
    (M' : Theory.ModelType.{u, v, u'} T') [Infinite M'] :
    (emTheory (I := I) M').IsFinitelySatisfiable := by
  classical
  intro fragment hfragment
  let requirement (q : fragment) : EMRequirement M' q :=
    emRequirement M' (hfragment q.property)
  let support : Finset I :=
    fragment.attach.biUnion fun q => (requirement q).support
  have hsupport (q : fragment) : (requirement q).support ⊆ support :=
    Finset.subset_biUnion_of_mem (fun q => (requirement q).support) (by simp)
  let U : Ultrafilter M' := freeUltrafilter M'
  have hrequirements (q : fragment) :
      ∀ᶠ sample in fubiniPower U support.card,
        (requirement q).Holds support sample :=
    (requirement q).eventually_holds support (hsupport q) U
  have hallRequirements :
      ∀ᶠ sample : Fin support.card → M' in fubiniPower U support.card,
        ∀ q : fragment, (requirement q).Holds support sample := by
    apply (Filter.eventually_all).2
    exact hrequirements
  have hinjective :
      ∀ᶠ sample : Fin support.card → M' in fubiniPower U support.card,
        Function.Injective sample :=
    eventually_injective_fubiniPower U (freeUltrafilter_le_cofinite M') support.card
  obtain ⟨sample, hsampleInjective, hsampleRequirements⟩ :=
    (hinjective.and hallRequirements).exists
  let values : I → M' := fun i =>
    if hi : i ∈ support then sample (requirementPosition support hi) else Classical.arbitrary M'
  have hvaluesInjective : Set.InjOn values (support : Set I) := by
    intro i hi j hj hij
    have hi' : i ∈ support := by simpa only [Finset.mem_coe] using hi
    have hj' : j ∈ support := by simpa only [Finset.mem_coe] using hj
    have hsample : sample (requirementPosition support hi) =
        sample (requirementPosition support hj) := by
      dsimp only [values] at hij
      simp only [dif_pos hi', dif_pos hj'] at hij
      simpa only using hij
    have hposition := hsampleInjective hsample
    have hsubtype : (⟨i, hi⟩ : support) = ⟨j, hj⟩ :=
      (support.orderIsoOfFin rfl).symm.injective hposition
    exact congrArg Subtype.val hsubtype
  letI : (SkolemLanguage L').Structure M' := skolemExpansionStructure
  letI : (constantsOn I).Structure M' := constantsOn.structure values
  have hbaseModel :
      M' ⊨ ((SkolemLanguage L').lhomWithConstants I).onTheory (skolemTheory M') :=
    (LHom.onTheory_model ((SkolemLanguage L').lhomWithConstants I)
      (skolemTheory M')).mpr (skolemExpansion_models_skolemTheory M')
  have hdistinctModel :
      M' ⊨ (SkolemLanguage L').distinctConstantsTheory (support : Set I) := by
    rw [(SkolemLanguage L').model_distinctConstantsTheory]
    exact hvaluesInjective
  have hmodel : M' ⊨ (fragment : (SkolemLanguage L')[[I]].Theory) := by
    rw [Theory.model_iff]
    intro θ hθ
    let q : fragment := ⟨θ, hθ⟩
    have hholds := hsampleRequirements q
    cases hrequirement : requirement q with
    | base hbase =>
        exact (Theory.model_iff _).mp hbaseModel θ hbase
    | distinct i j hij hsentence =>
        change (((SkolemLanguage L').con i).term.equal
          ((SkolemLanguage L').con j).term).not = θ at hsentence
        have hi : i ∈ support := hsupport q (by
          rw [hrequirement]
          simp [EMRequirement.support])
        have hj : j ∈ support := hsupport q (by
          rw [hrequirement]
          simp [EMRequirement.support])
        have hmem : (((SkolemLanguage L').con i).term.equal
            ((SkolemLanguage L').con j).term).not ∈
            (SkolemLanguage L').distinctConstantsTheory (support : Set I) := by
          rw [Language.distinctConstantsTheory]
          refine ⟨(i, j), ?_, rfl⟩
          simp [hi, hj, hij]
        rw [← hsentence]
        exact (Theory.model_iff _).mp hdistinctModel _ hmem
    | indiscernibility n φ a b hab hsentence =>
        change indiscernibilitySentence φ a b = θ at hsentence
        have ha (i : Fin n) : a i ∈ support := hsupport q (by
          rw [hrequirement]
          exact EMRequirement.left_mem_support (M' := M') (hab := hab)
            (hθ := hsentence) i)
        have hb (i : Fin n) : b i ∈ support := hsupport q (by
          rw [hrequirement]
          exact EMRequirement.right_mem_support (M' := M') (hab := hab)
            (hθ := hsentence) i)
        let leftPosition : Fin n → Fin support.card := fun i =>
          requirementPosition support (ha i)
        let rightPosition : Fin n → Fin support.card := fun i =>
          requirementPosition support (hb i)
        have hleftValues : values ∘ a = sample ∘ leftPosition := by
          funext i
          simp [values, leftPosition, ha i]
        have hrightValues : values ∘ b = sample ∘ rightPosition := by
          funext i
          simp [values, rightPosition, hb i]
        have hformula : φ.Realize (values ∘ a) ↔ φ.Realize (values ∘ b) := by
          rw [hleftValues, hrightValues]
          simp only [hrequirement, EMRequirement.Holds] at hholds
          simpa [leftPosition, rightPosition] using hholds ha hb
        rw [← hsentence]
        exact (realize_indiscernibilitySentence values φ a b).mpr hformula
  letI : M' ⊨ (fragment : (SkolemLanguage L')[[I]].Theory) := hmodel
  exact Theory.Model.isSatisfiable M'

theorem emTheory_isSatisfiable
    (M' : Theory.ModelType.{u, v, u'} T') [Infinite M'] :
    (emTheory (I := I) M').IsSatisfiable :=
  Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    (emTheory_isFinitelySatisfiable (I := I) M')

/-- The reduct of an EM model to the fixed complete Skolem theory. -/
noncomputable def emSkolemModel (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    Theory.ModelType.{max u v, v, w'} (skolemTheory M') :=
  let mapped : Theory.ModelType.{max (max u v) u', v, w'}
      (((SkolemLanguage L').lhomWithConstants I).onTheory (skolemTheory M')) :=
    (P.is_model.mono (emTheory_base_subset M')).bundled
  mapped.reduct ((SkolemLanguage L').lhomWithConstants I)

/-- The Skolem hull generated by the designated EM sequence. -/
noncomputable def emSkolemHull (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    (SkolemLanguage L').Substructure (emSkolemModel M' P) :=
  Substructure.closure (SkolemLanguage L')
    (Set.range fun i => (show emSkolemModel M' P from emSequence M' P i))

/-- The original-language reduct of the EM Skolem hull, packaged as a model of `T'`. -/
noncomputable def emHullElementary (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    L'.ElementarySubstructure (skolemTheoryReduct M' (emSkolemModel M' P)) :=
  elementarySkolemTheoryReduct M' (emSkolemModel M' P) (emSkolemHull M' P)

/-- The original-language reduct of the EM Skolem hull, packaged as a model of `T'`. -/
noncomputable def emHullModel (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    Theory.ModelType.{u, v, w'} T' := by
  exact (emHullElementary M' P).toModel T'

def emHullModelToSkolemHull
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    emHullModel M' P → emSkolemHull M' P := fun x => ⟨x.1, x.2⟩

@[simp] theorem emHullModelToSkolemHull_val
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (x : emHullModel M' P) : (emHullModelToSkolemHull M' P x).1 = x.1 :=
  rfl

/-- The designated sequence, regarded as lying in its generated Skolem hull. -/
noncomputable def emHullSequence (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    I → emSkolemHull M' P := fun i =>
  ⟨emSequence M' P i, Substructure.subset_closure ⟨i, rfl⟩⟩

theorem emSequence_injective (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    Function.Injective (emSequence M' P) := by
  have hmodel : P ⊨ (SkolemLanguage L').distinctConstantsTheory (Set.univ : Set I) :=
    P.is_model.mono (emTheory_distinct_subset M')
  exact Set.injOn_univ.mp
    (((SkolemLanguage L').model_distinctConstantsTheory Set.univ).mp hmodel)

theorem emHullSequence_injective (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    Function.Injective (emHullSequence M' P) := by
  intro i j hij
  exact emSequence_injective M' P (congrArg Subtype.val hij)

theorem emHullModel_card_eq_hull (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    #(emHullModel M' P) = #(emSkolemHull M' P) := by
  rfl

theorem emHullModel_card_eq {L₀ : Language.{0, 0}} {T₀ : L₀.Theory} {I₀ : Type} [LinearOrder I₀]
    (hL : L₀.card ≤ ℵ₀)
    (M₀ : Theory.ModelType.{0, 0, 0} T₀) [Infinite M₀]
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hI : #I₀ = κ)
    (P₀ : Theory.ModelType.{0, 0, 0} (emTheory (I := I₀) M₀)) :
    #(emHullModel M₀ P₀) = κ := by
  have hlower : κ ≤ #(emSkolemHull M₀ P₀) := by
    rw [← hI]
    exact Cardinal.mk_le_of_injective (emHullSequence_injective M₀ P₀)
  have hrange : #(Set.range (fun i =>
      (show emSkolemModel M₀ P₀ from emSequence M₀ P₀ i))) ≤ #I₀ :=
    Cardinal.mk_range_le
  have hfunctions : #(Σ n, (SkolemLanguage L₀).Functions n) ≤ ℵ₀ :=
    Language.card_functions_sum_skolem₁_le.trans (max_le le_rfl hL)
  have hrangeκ : #(Set.range (fun i =>
      (show emSkolemModel M₀ P₀ from emSequence M₀ P₀ i))) ≤ κ :=
    hrange.trans_eq hI
  have hfunctionsκ : #(Σ n, (SkolemLanguage L₀).Functions n) ≤ κ :=
    hfunctions.trans hκ.le
  have hsum : #(Set.range (fun i =>
      (show emSkolemModel M₀ P₀ from emSequence M₀ P₀ i))) +
        #(Σ n, (SkolemLanguage L₀).Functions n) ≤ κ := by
    refine (add_le_add hrangeκ hfunctionsκ).trans_eq ?_
    exact Cardinal.add_eq_left hκ.le le_rfl
  have hupper : #(emSkolemHull M₀ P₀) ≤ κ := by
    have hclosure := Substructure.lift_card_closure_le (L := SkolemLanguage L₀)
      (s := Set.range fun i =>
        (show emSkolemModel M₀ P₀ from emSequence M₀ P₀ i))
    have hbound := hclosure.trans (by
      simpa only [Cardinal.lift_id] using max_le hκ.le hsum)
    simpa only [emSkolemHull, Cardinal.lift_id] using hbound
  rw [emHullModel_card_eq_hull]
  exact le_antisymm hupper hlower

theorem emSequence_orderIndiscernible (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    @OrderIndiscernible I _ (SkolemLanguage L') P
      (@LHom.reduct (SkolemLanguage L') (SkolemLanguage L')[[I]]
        ((SkolemLanguage L').lhomWithConstants I) P P.struc)
      (emSequence M' P) := by
  intro n φ a b hab
  let θ := indiscernibilitySentence φ a b
  have hθscheme : θ ∈ indiscernibilityTheory (L' := L') (I := I) :=
    ⟨n, φ, a, b, hab, rfl⟩
  have hθ : P ⊨ θ :=
    (Theory.model_iff (emTheory M')).mp P.is_model θ
      (emTheory_indiscernibility_subset M' hθscheme)
  let values : I → P := emSequence M' P
  let original : (SkolemLanguage L')[[I]].Structure P := P.struc
  let base : (SkolemLanguage L').Structure P :=
    @LHom.reduct (SkolemLanguage L') (SkolemLanguage L')[[I]]
      ((SkolemLanguage L').lhomWithConstants I) P original
  let constants : (constantsOn I).Structure P := constantsOn.structure values
  let generated : (SkolemLanguage L')[[I]].Structure P :=
    @Language.sumStructure (SkolemLanguage L') (constantsOn I) P base constants
  have hgenerated : generated = original := by
    apply Structure.ext
    · funext arity function arguments
      rcases function with function | index
      · rfl
      · cases arity with
        | zero =>
            change values index =
              @Structure.funMap (SkolemLanguage L')[[I]] P original 0
                (Sum.inr index) arguments
            rw [Unique.eq_default arguments]
            rfl
        | succ arity => exact isEmptyElim index
    · funext arity relation arguments
      rcases relation with relation | index
      · rfl
      · exact isEmptyElim index
  letI : (SkolemLanguage L').Structure P := base
  letI : (constantsOn I).Structure P := constants
  have hgeneratedModel : P ⊨ θ := by
    change @Sentence.Realize (SkolemLanguage L')[[I]] P generated θ
    rw [hgenerated]
    exact hθ
  exact (realize_indiscernibilitySentence values φ a b).mp hgeneratedModel

theorem OrderIndiscernible.realize_iff_of_finite
    {J : Type u'} [LinearOrder J] {K : Language.{u, v}}
    {N : Type w'} [K.Structure N] (sequence : J → N)
    (hindiscernible : OrderIndiscernible (L' := K) sequence)
    {β : Type v'} [Fintype β] (φ : K.Formula β) (a b : β → J)
    (hab : ∀ i j, (a i < a j ↔ b i < b j) ∧ (a i = a j ↔ b i = b j)) :
    φ.Realize (sequence ∘ a) ↔ φ.Realize (sequence ∘ b) := by
  let equivalence : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let left : Fin (Fintype.card β) → J := a ∘ equivalence.symm
  let right : Fin (Fintype.card β) → J := b ∘ equivalence.symm
  have horder : SameOrderType left right := by
    intro i j
    exact hab (equivalence.symm i) (equivalence.symm j)
  have hformula := hindiscernible (Fintype.card β) (φ.relabel equivalence) left right horder
  calc
    φ.Realize (sequence ∘ a) ↔
        (φ.relabel equivalence).Realize (sequence ∘ left) := by
      rw [Formula.realize_relabel]
      have hvalues : (sequence ∘ left) ∘ equivalence = sequence ∘ a := by
        funext i
        simp [left, equivalence]
      rw [hvalues]
    _ ↔ (φ.relabel equivalence).Realize (sequence ∘ right) := hformula
    _ ↔ φ.Realize (sequence ∘ b) := by
      rw [Formula.realize_relabel]
      have hvalues : (sequence ∘ right) ∘ equivalence = sequence ∘ b := by
        funext i
        simp [right, equivalence]
      rw [hvalues]

noncomputable def emSequenceRangeEquiv
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    I ≃ Set.range (fun i => (show emSkolemModel M' P from emSequence M' P i)) := by
  let forward : I → Set.range (fun i =>
      (show emSkolemModel M' P from emSequence M' P i)) := fun i =>
    ⟨emSequence M' P i, ⟨i, rfl⟩⟩
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · intro i j hij
    exact emSequence_injective M' P (congrArg Subtype.val hij)
  · rintro ⟨x, i, rfl⟩
    exact ⟨i, rfl⟩

theorem exists_emHullTerm
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (x : emSkolemHull M' P) :
    ∃ term : (SkolemLanguage L').Term I,
      term.realize (fun i => (show emSkolemModel M' P from emSequence M' P i)) = x := by
  have hx : x.1 ∈ Substructure.closure (SkolemLanguage L')
      (Set.range fun i => (show emSkolemModel M' P from emSequence M' P i)) := x.2
  rw [Substructure.mem_closure_iff_exists_term] at hx
  obtain ⟨term, hterm⟩ := hx
  let equivalence := emSequenceRangeEquiv M' P
  refine ⟨term.relabel equivalence.symm, ?_⟩
  rw [Term.realize_relabel]
  have hvalues :
      (fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ equivalence.symm =
        (Subtype.val : Set.range (fun i =>
          (show emSkolemModel M' P from emSequence M' P i)) → emSkolemModel M' P) := by
    funext value
    exact congrArg Subtype.val (equivalence.apply_symm_apply value)
  rw [hvalues, hterm]

noncomputable def emHullTerm
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (x : emSkolemHull M' P) : (SkolemLanguage L').Term I :=
  Classical.choose (exists_emHullTerm M' P x)

theorem emHullTerm_realize
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (x : emSkolemHull M' P) :
    (emHullTerm M' P x).realize
        (fun i => (show emSkolemModel M' P from emSequence M' P i)) = x :=
  Classical.choose_spec (exists_emHullTerm M' P x)

noncomputable def emHullTermIndices
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (x : emSkolemHull M' P) : Fin (emHullTerm M' P x).varFinset.card → I :=
  (emHullTerm M' P x).varFinset.orderEmbOfFin rfl

noncomputable def emHullTermIndexEmbedding
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (x : emSkolemHull M' P) : Fin (emHullTerm M' P x).varFinset.card ↪o I :=
  (emHullTerm M' P x).varFinset.orderEmbOfFin rfl

noncomputable def emHullTermShape
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (x : emSkolemHull M' P) :
    (SkolemLanguage L').Term (Fin (emHullTerm M' P x).varFinset.card) :=
  (emHullTerm M' P x).restrictVar
    ((emHullTerm M' P x).varFinset.orderIsoOfFin rfl).symm

theorem emHullTermShape_realize
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (x : emSkolemHull M' P) :
    (emHullTermShape M' P x).realize
        ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
          emHullTermIndices M' P x) = x := by
  rw [emHullTermShape, Term.realize_restrictVar]
  · exact emHullTerm_realize M' P x
  · intro index
    change (emSequence M' P)
        ((emHullTerm M' P x).varFinset.orderEmbOfFin rfl
          (((emHullTerm M' P x).varFinset.orderIsoOfFin rfl).symm index)) =
      emSequence M' P index.1
    congr 1
    exact congrArg Subtype.val
      ((emHullTerm M' P x).varFinset.orderIsoOfFin rfl |>.apply_symm_apply index)

/-- The union of the finite EM-index supports of a set of hull parameters. -/
noncomputable def emParameterIndexSupport
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) : Set I :=
  Set.range fun source : Σ parameter : parameters,
      (emHullTerm M' P (emHullModelToSkolemHull M' P parameter.1)).varFinset => source.2.1

theorem emParameterIndexSupport_countable
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) [Countable parameters] :
    (emParameterIndexSupport M' P parameters).Countable := by
  unfold emParameterIndexSupport
  exact Set.countable_range _

noncomputable def emParameterTerm
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) (parameter : parameters) :
    (SkolemLanguage L').Term (emParameterIndexSupport M' P parameters) :=
  (emHullTerm M' P (emHullModelToSkolemHull M' P parameter.1)).restrictVar fun index =>
    ⟨index.1, ⟨⟨parameter, index⟩, rfl⟩⟩

theorem emParameterTerm_realize
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) (parameter : parameters) :
    (emParameterTerm M' P parameters parameter).realize
        ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ Subtype.val) =
      emHullModelToSkolemHull M' P parameter.1 := by
  rw [emParameterTerm, Term.realize_restrictVar]
  · exact emHullTerm_realize M' P (emHullModelToSkolemHull M' P parameter.1)
  · intro index
    rfl

/-- The comparisons of an index with every point of a fixed support set. -/
def cutSignature {J : Type u'} [LinearOrder J] (support : Set J) (index : J) :
    support → Prop × Prop × Prop := fun point =>
  (index < point.1, index = point.1, point.1 < index)

/-- The cut signatures realized in a fixed well-ordered index set. -/
abbrev CutPattern {J : Type u'} [LinearOrder J] (support : Set J) :=
  Set.range (cutSignature support)

theorem cutSignature_range_countable {J : Type u'} [LinearOrder J] [WellFoundedLT J]
    (support : Set J) [Countable support] :
    (Set.range (cutSignature support)).Countable := by
  let afterAll : support → Prop × Prop × Prop := fun _ => (False, False, True)
  let immediatelyBefore : support → support → Prop × Prop × Prop := fun point other =>
    (point.1 ≤ other.1, False, other.1 < point.1)
  let comparisonPatterns : Set (support → Prop × Prop × Prop) :=
    Set.insert afterAll
      (Set.range (fun point : support => cutSignature support point.1) ∪
        Set.range immediatelyBefore)
  have hcomparisonPatterns : comparisonPatterns.Countable :=
    (Set.countable_range (fun point : support => cutSignature support point.1)).union
      (Set.countable_range immediatelyBefore) |>.insert afterAll
  refine hcomparisonPatterns.mono ?_
  rintro pattern ⟨index, rfl⟩
  let upper : Set J := support ∩ Set.Ici index
  by_cases hupper : upper.Nonempty
  · let least : J := (IsWellFounded.wf (r := (· < ·))).min upper hupper
    have hleast : least ∈ upper :=
      (IsWellFounded.wf (r := (· < ·))).min_mem upper hupper
    have hindexLeast : index ≤ least := hleast.2
    let leastPoint : support := ⟨least, hleast.1⟩
    by_cases hequal : index = least
    · refine Set.mem_insert_iff.mpr (Or.inr (Set.mem_union_left _ ?_))
      exact ⟨leastPoint, by simp [leastPoint, hequal]⟩
    · refine Set.mem_insert_iff.mpr (Or.inr (Set.mem_union_right _ ?_))
      refine ⟨leastPoint, ?_⟩
      symm
      funext point
      apply Prod.ext
      · apply propext
        constructor
        · intro hindexPoint
          exact (IsWellFounded.wf (r := (· < ·))).min_le
            (show point.1 ∈ upper from ⟨point.2, hindexPoint.le⟩)
        · intro hleastPoint
          exact (lt_of_le_of_ne hindexLeast hequal).trans_le hleastPoint
      · apply Prod.ext
        · apply propext
          constructor
          · intro hindexPoint
            apply hequal
            apply le_antisymm hindexLeast
            exact ((IsWellFounded.wf (r := (· < ·))).min_le
              (show point.1 ∈ upper from ⟨point.2, hindexPoint.le⟩)).trans_eq
                hindexPoint.symm
          · exact False.elim
        · apply propext
          constructor
          · intro hpointIndex
            exact hpointIndex.trans_le hindexLeast
          · intro hpointLeast
            exact lt_of_not_ge fun hindexPoint =>
              not_lt_of_ge ((IsWellFounded.wf (r := (· < ·))).min_le
                (show point.1 ∈ upper from ⟨point.2, hindexPoint⟩)) hpointLeast
  · refine Set.mem_insert_iff.mpr (Or.inl ?_)
    funext point
    apply Prod.ext
    · apply propext
      exact ⟨fun h => hupper ⟨point.1, point.2, h.le⟩, False.elim⟩
    · apply Prod.ext
      · apply propext
        exact ⟨fun h => hupper ⟨point.1, point.2, h.le⟩, False.elim⟩
      · apply propext
        constructor
        · intro _
          trivial
        · intro _
          exact lt_of_not_ge fun hindexPoint =>
            hupper ⟨point.1, point.2, hindexPoint⟩

noncomputable instance cutPattern_countable {J : Type u'} [LinearOrder J] [WellFoundedLT J]
    (support : Set J) [Countable support] : Countable (CutPattern support) :=
  (cutSignature_range_countable support).to_subtype

/-- A finite Skolem term together with the cuts of its ordered EM-index support. -/
structure TermPatternCode (K : Language.{u, v}) {J : Type u'} [LinearOrder J]
    (support : Set J) where
  arity : ℕ
  shape : K.Term (Fin arity)
  cuts : List (CutPattern support)

noncomputable def termPatternCodeEquiv (K : Language.{u, v})
    {J : Type u'} [LinearOrder J] (support : Set J) :
    TermPatternCode K support ≃
      Σ arity : ℕ, K.Term (Fin arity) × List (CutPattern support) where
  toFun code := ⟨code.arity, code.shape, code.cuts⟩
  invFun code := ⟨code.1, code.2.1, code.2.2⟩
  left_inv code := by cases code; rfl
  right_inv code := by cases code; rfl

noncomputable instance termPatternCode_countable (K : Language.{u, v})
    {J : Type u'} [LinearOrder J] [WellFoundedLT J] (support : Set J)
    [Countable support] [Countable (Σ n, K.Functions n)] :
  Countable (TermPatternCode K support) :=
  Countable.of_equiv
    (Σ arity : ℕ, K.Term (Fin arity) × List (CutPattern support))
    (termPatternCodeEquiv K support).symm

noncomputable def emHullTermPattern
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) (x : emHullModel M' P) :
    TermPatternCode (SkolemLanguage L') (emParameterIndexSupport M' P parameters) where
  arity := (emHullTerm M' P (emHullModelToSkolemHull M' P x)).varFinset.card
  shape := emHullTermShape M' P (emHullModelToSkolemHull M' P x)
  cuts := List.ofFn fun index =>
    ⟨cutSignature (emParameterIndexSupport M' P parameters)
      (emHullTermIndices M' P (emHullModelToSkolemHull M' P x) index),
      ⟨emHullTermIndices M' P (emHullModelToSkolemHull M' P x) index, rfl⟩⟩

theorem sameOrderType_sum_of_cutPatterns {J : Type u'} [LinearOrder J]
    (support : Set J) {n : ℕ} (left right : Fin n ↪o J)
    (hcuts : ∀ index,
      (⟨cutSignature support (left index), ⟨left index, rfl⟩⟩ : CutPattern support) =
        ⟨cutSignature support (right index), ⟨right index, rfl⟩⟩) :
    ∀ i j : support ⊕ Fin n,
      ((Sum.elim Subtype.val left i < Sum.elim Subtype.val left j ↔
          Sum.elim Subtype.val right i < Sum.elim Subtype.val right j) ∧
        (Sum.elim Subtype.val left i = Sum.elim Subtype.val left j ↔
          Sum.elim Subtype.val right i = Sum.elim Subtype.val right j)) := by
  intro i j
  rcases i with point | index <;> rcases j with other | otherIndex
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · have hsignature := congrFun (congrArg Subtype.val (hcuts otherIndex)) point
    refine ⟨Iff.of_eq (congrArg (fun comparison => comparison.2.2) hsignature), ?_⟩
    have hequality := Iff.of_eq (congrArg (fun comparison => comparison.2.1) hsignature)
    exact ⟨fun h => (hequality.mp h.symm).symm, fun h => (hequality.mpr h.symm).symm⟩
  · have hsignature := congrFun (congrArg Subtype.val (hcuts index)) other
    exact ⟨Iff.of_eq (congrArg (fun comparison => comparison.1) hsignature),
      Iff.of_eq (congrArg (fun comparison => comparison.2.1) hsignature)⟩
  · exact ⟨left.lt_iff_lt.trans right.lt_iff_lt.symm,
      left.eq_iff_eq.trans right.eq_iff_eq.symm⟩

noncomputable def emFormulaSubstitution
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) {n : ℕ}
    (target : (SkolemLanguage L').Term (Fin n)) :
    parameters ⊕ Fin 1 →
      (SkolemLanguage L').Term (emParameterIndexSupport M' P parameters ⊕ Fin n) :=
  Sum.elim
    (fun parameter => (emParameterTerm M' P parameters parameter).relabel Sum.inl)
    (fun _ => target.relabel Sum.inr)

noncomputable def emSubstitutedFormula
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P))
    (φ : L'.Formula (parameters ⊕ Fin 1)) {n : ℕ}
    (target : (SkolemLanguage L').Term (Fin n)) :
    (SkolemLanguage L').Formula (emParameterIndexSupport M' P parameters ⊕ Fin n) :=
  (LHom.sumInl.onFormula φ).subst (emFormulaSubstitution M' P parameters target)

theorem realize_emSubstitutedFormula
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P))
    (φ : L'.Formula (parameters ⊕ Fin 1)) {n : ℕ}
    (target : (SkolemLanguage L').Term (Fin n)) (indices : Fin n → I)
    (x : emSkolemHull M' P)
    (htarget : target.realize
      ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ indices) = x) :
    (emSubstitutedFormula M' P parameters φ target).Realize
        ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
          Sum.elim Subtype.val indices) ↔
      φ.Realize (Sum.elim (fun parameter =>
          ((emHullModelToSkolemHull M' P parameter.1).1 : emSkolemModel M' P))
        (fun _ => (x.1 : emSkolemModel M' P))) := by
  letI : L'.Structure (emSkolemModel M' P) :=
    (skolemTheoryReduct M' (emSkolemModel M' P)).struc
  unfold emSubstitutedFormula
  change BoundedFormula.Realize
      ((LHom.sumInl.onFormula φ).subst (emFormulaSubstitution M' P parameters target))
      ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
        Sum.elim Subtype.val indices) default ↔ _
  rw [BoundedFormula.realize_subst]
  let values : emParameterIndexSupport M' P parameters ⊕ Fin n → emSkolemModel M' P :=
    (fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
      Sum.elim Subtype.val indices
  have hvalues :
      (fun input =>
        (emFormulaSubstitution M' P parameters target input).realize values) =
        Sum.elim (fun parameter =>
            ((emHullModelToSkolemHull M' P parameter.1).1 : emSkolemModel M' P))
          (fun _ => (x.1 : emSkolemModel M' P)) := by
    funext input
    rcases input with parameter | index
    · change ((emParameterTerm M' P parameters parameter).relabel Sum.inl).realize values =
        ((emHullModelToSkolemHull M' P parameter.1).1 : emSkolemModel M' P)
      rw [Term.realize_relabel]
      rw [show values ∘ Sum.inl =
          (fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ Subtype.val from by
        funext input
        rfl]
      exact emParameterTerm_realize M' P parameters parameter
    · change (target.relabel Sum.inr).realize values = (x.1 : emSkolemModel M' P)
      rw [Term.realize_relabel]
      rw [show values ∘ Sum.inr =
          (fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ indices from by
        funext input
        rfl]
      exact htarget
  rw [hvalues]
  change (LHom.sumInl.onFormula φ).Realize
      (Sum.elim (fun parameter =>
          ((emHullModelToSkolemHull M' P parameter.1).1 : emSkolemModel M' P))
        (fun _ => (x.1 : emSkolemModel M' P))) ↔ _
  exact LHom.realize_onFormula LHom.sumInl φ

theorem realize_emSubstitutedFormula_iff_of_cutPatterns
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P))
    (φ : L'.Formula (parameters ⊕ Fin 1)) {n : ℕ}
    (target : (SkolemLanguage L').Term (Fin n)) (left right : Fin n ↪o I)
    (hcuts : ∀ index,
      (⟨cutSignature (emParameterIndexSupport M' P parameters) (left index),
          ⟨left index, rfl⟩⟩ : CutPattern (emParameterIndexSupport M' P parameters)) =
        ⟨cutSignature (emParameterIndexSupport M' P parameters) (right index),
          ⟨right index, rfl⟩⟩) :
    (emSubstitutedFormula M' P parameters φ target).Realize
        ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
          Sum.elim Subtype.val left) ↔
      (emSubstitutedFormula M' P parameters φ target).Realize
        ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
          Sum.elim Subtype.val right) := by
  let transformed := emSubstitutedFormula M' P parameters φ target
  let restricted : (SkolemLanguage L').Formula transformed.freeVarFinset :=
    transformed.restrictFreeVar id
  let leftIndices : transformed.freeVarFinset → I :=
    Sum.elim Subtype.val left ∘ Subtype.val
  let rightIndices : transformed.freeVarFinset → I :=
    Sum.elim Subtype.val right ∘ Subtype.val
  have hsameOrder : ∀ i j,
      (leftIndices i < leftIndices j ↔ rightIndices i < rightIndices j) ∧
        (leftIndices i = leftIndices j ↔ rightIndices i = rightIndices j) := by
    intro i j
    exact sameOrderType_sum_of_cutPatterns
      (emParameterIndexSupport M' P parameters) left right hcuts i.1 j.1
  have hfinite := OrderIndiscernible.realize_iff_of_finite
    (fun i => (show emSkolemModel M' P from emSequence M' P i))
    (emSequence_orderIndiscernible M' P)
    restricted leftIndices rightIndices hsameOrder
  have hrestrictLeft :
      BoundedFormula.Realize restricted
          ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ leftIndices)
          default ↔
        BoundedFormula.Realize transformed
          ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
            Sum.elim Subtype.val left) default := by
    simpa [restricted, leftIndices, Function.comp_assoc] using
      (BoundedFormula.realize_restrictFreeVar
        (φ := transformed) (f := id)
        (v := (fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ leftIndices)
        ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
          Sum.elim Subtype.val left) (by intro index; rfl))
  have hrestrictRight :
      BoundedFormula.Realize restricted
          ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ rightIndices)
          default ↔
        BoundedFormula.Realize transformed
          ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
            Sum.elim Subtype.val right) default := by
    simpa [restricted, rightIndices, Function.comp_assoc] using
      (BoundedFormula.realize_restrictFreeVar
        (φ := transformed) (f := id)
        (v := (fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ rightIndices)
        ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
          Sum.elim Subtype.val right) (by intro index; rfl))
  exact hrestrictLeft.symm.trans (hfinite.trans hrestrictRight)

theorem typeOverOf_eq_of_termPattern
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) {n : ℕ}
    (target : (SkolemLanguage L').Term (Fin n)) (left right : Fin n ↪o I)
    (hcuts : ∀ index,
      (⟨cutSignature (emParameterIndexSupport M' P parameters) (left index),
          ⟨left index, rfl⟩⟩ : CutPattern (emParameterIndexSupport M' P parameters)) =
        ⟨cutSignature (emParameterIndexSupport M' P parameters) (right index),
          ⟨right index, rfl⟩⟩)
    (x y : emHullModel M' P)
    (hx : target.realize
      ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ left) =
        emHullModelToSkolemHull M' P x)
    (hy : target.realize
      ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ right) =
        emHullModelToSkolemHull M' P y) :
    typeOverOf (L := L') parameters (fun _ : Fin 1 => x) =
      typeOverOf (L := L') parameters (fun _ : Fin 1 => y) := by
  apply SetLike.ext
  intro θ
  unfold typeOverOf
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  let namedFormula : L'[[parameters]].Formula (Fin 1) := Formula.equivSentence.symm θ
  let baseFormula : L'.Formula (parameters ⊕ Fin 1) :=
    BoundedFormula.constantsVarsEquiv namedFormula
  let leftTuple : Fin 1 → emHullModel M' P := fun _ => x
  let rightTuple : Fin 1 → emHullModel M' P := fun _ => y
  let leftValues : parameters ⊕ Fin 1 → emHullModel M' P :=
    Sum.elim Subtype.val leftTuple
  let rightValues : parameters ⊕ Fin 1 → emHullModel M' P :=
    Sum.elim Subtype.val rightTuple
  have hnamedLeft :
      BoundedFormula.Realize baseFormula leftValues default ↔
        BoundedFormula.Realize namedFormula leftTuple default := by
    simpa [baseFormula, leftValues, leftTuple] using
      (BoundedFormula.realize_constantsVarsEquiv
        (φ := namedFormula) (v := leftTuple) (xs := default))
  have hnamedRight :
      BoundedFormula.Realize baseFormula rightValues default ↔
        BoundedFormula.Realize namedFormula rightTuple default := by
    simpa [baseFormula, rightValues, rightTuple] using
      (BoundedFormula.realize_constantsVarsEquiv
        (φ := namedFormula) (v := rightTuple) (xs := default))
  let embedding := (emHullElementary M' P).subtype
  have helementaryLeft :
      baseFormula.Realize (embedding ∘ leftValues) ↔ baseFormula.Realize leftValues :=
    embedding.map_formula baseFormula leftValues
  have helementaryRight :
      baseFormula.Realize (embedding ∘ rightValues) ↔ baseFormula.Realize rightValues :=
    embedding.map_formula baseFormula rightValues
  let leftAmbient : parameters ⊕ Fin 1 → emSkolemModel M' P :=
    Sum.elim (fun parameter =>
      ((emHullModelToSkolemHull M' P parameter.1).1 : emSkolemModel M' P))
      (fun _ => ((emHullModelToSkolemHull M' P x).1 : emSkolemModel M' P))
  let rightAmbient : parameters ⊕ Fin 1 → emSkolemModel M' P :=
    Sum.elim (fun parameter =>
      ((emHullModelToSkolemHull M' P parameter.1).1 : emSkolemModel M' P))
      (fun _ => ((emHullModelToSkolemHull M' P y).1 : emSkolemModel M' P))
  have hleftAmbient : embedding ∘ leftValues = leftAmbient := by
    funext input
    rcases input with parameter | index <;> rfl
  have hrightAmbient : embedding ∘ rightValues = rightAmbient := by
    funext input
    rcases input with parameter | index <;> rfl
  have helementaryLeft' :
      baseFormula.Realize leftAmbient ↔ baseFormula.Realize leftValues := by
    rw [← hleftAmbient]
    exact helementaryLeft
  have helementaryRight' :
      baseFormula.Realize rightAmbient ↔ baseFormula.Realize rightValues := by
    rw [← hrightAmbient]
    exact helementaryRight
  have hsubstitutionLeft := realize_emSubstitutedFormula M' P parameters baseFormula
    target left (emHullModelToSkolemHull M' P x) hx
  have hsubstitutionRight := realize_emSubstitutedFormula M' P parameters baseFormula
    target right (emHullModelToSkolemHull M' P y) hy
  have hindiscernible := realize_emSubstitutedFormula_iff_of_cutPatterns
    M' P parameters baseFormula target left right hcuts
  exact hnamedLeft.symm.trans <| helementaryLeft'.symm.trans <|
    hsubstitutionLeft.symm.trans <| hindiscernible.trans <|
    hsubstitutionRight.trans <| helementaryRight'.trans hnamedRight

theorem typeOverOf_eq_of_termPatternComponents
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) {n m : ℕ}
    (leftShape : (SkolemLanguage L').Term (Fin n))
    (rightShape : (SkolemLanguage L').Term (Fin m))
    (left : Fin n ↪o I) (right : Fin m ↪o I)
    (harity : n = m) (hshape : HEq leftShape rightShape)
    (hcuts :
      List.ofFn (fun index =>
        (⟨cutSignature (emParameterIndexSupport M' P parameters) (left index),
          ⟨left index, rfl⟩⟩ : CutPattern (emParameterIndexSupport M' P parameters))) =
      List.ofFn (fun index =>
        (⟨cutSignature (emParameterIndexSupport M' P parameters) (right index),
          ⟨right index, rfl⟩⟩ : CutPattern (emParameterIndexSupport M' P parameters))))
    (x y : emHullModel M' P)
    (hx : leftShape.realize
      ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ left) =
        emHullModelToSkolemHull M' P x)
    (hy : rightShape.realize
      ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘ right) =
        emHullModelToSkolemHull M' P y) :
    typeOverOf (L := L') parameters (fun _ : Fin 1 => x) =
      typeOverOf (L := L') parameters (fun _ : Fin 1 => y) := by
  subst m
  have hshapeEq : leftShape = rightShape := eq_of_heq hshape
  have hcutsPointwise : ∀ index,
      (⟨cutSignature (emParameterIndexSupport M' P parameters) (left index),
        ⟨left index, rfl⟩⟩ : CutPattern (emParameterIndexSupport M' P parameters)) =
      ⟨cutSignature (emParameterIndexSupport M' P parameters) (right index),
        ⟨right index, rfl⟩⟩ := by
    intro index
    have hget := congrArg (fun cuts => cuts[index.val]?) hcuts
    simpa using hget
  exact typeOverOf_eq_of_termPattern M' P parameters leftShape left right
    hcutsPointwise x y hx (by rw [hshapeEq]; exact hy)

theorem emHullTermPattern_eq_imp_typeOverOf_eq
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) (x y : emHullModel M' P)
    (hpattern : emHullTermPattern M' P parameters x =
      emHullTermPattern M' P parameters y) :
    typeOverOf (L := L') parameters (fun _ : Fin 1 => x) =
      typeOverOf (L := L') parameters (fun _ : Fin 1 => y) := by
  let xHull := emHullModelToSkolemHull M' P x
  let yHull := emHullModelToSkolemHull M' P y
  change TermPatternCode.mk
      (emHullTerm M' P xHull).varFinset.card
      (emHullTermShape M' P xHull)
      (List.ofFn fun index =>
        (⟨cutSignature (emParameterIndexSupport M' P parameters)
            (emHullTermIndices M' P xHull index),
          ⟨emHullTermIndices M' P xHull index, rfl⟩⟩ :
            CutPattern (emParameterIndexSupport M' P parameters))) =
    TermPatternCode.mk
      (emHullTerm M' P yHull).varFinset.card
      (emHullTermShape M' P yHull)
      (List.ofFn fun index =>
        (⟨cutSignature (emParameterIndexSupport M' P parameters)
            (emHullTermIndices M' P yHull index),
          ⟨emHullTermIndices M' P yHull index, rfl⟩⟩ :
            CutPattern (emParameterIndexSupport M' P parameters))) at hpattern
  rw [TermPatternCode.mk.injEq] at hpattern
  rcases hpattern with ⟨harity, hshape, hcutsList⟩
  have hx : (emHullTermShape M' P xHull).realize
      ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
        emHullTermIndexEmbedding M' P xHull) = xHull := by
    simpa [emHullTermIndices, emHullTermIndexEmbedding] using
      emHullTermShape_realize M' P xHull
  have hy : (emHullTermShape M' P yHull).realize
      ((fun i => (show emSkolemModel M' P from emSequence M' P i)) ∘
        emHullTermIndexEmbedding M' P yHull) = yHull := by
    simpa [emHullTermIndices, emHullTermIndexEmbedding] using
      emHullTermShape_realize M' P yHull
  exact typeOverOf_eq_of_termPatternComponents M' P parameters
    (emHullTermShape M' P xHull) (emHullTermShape M' P yHull)
    (emHullTermIndexEmbedding M' P xHull) (emHullTermIndexEmbedding M' P yHull)
    harity hshape (by
      simpa [emHullTermIndices, emHullTermIndexEmbedding] using hcutsList)
    x y hx hy

noncomputable def emHullTermPatternRepresentative
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P))
    (code : Set.range (emHullTermPattern M' P parameters)) : emHullModel M' P :=
  Classical.choose code.2

theorem emHullTermPatternRepresentative_pattern
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P))
    (code : Set.range (emHullTermPattern M' P parameters)) :
    emHullTermPattern M' P parameters (emHullTermPatternRepresentative M' P parameters code) =
      code.1 :=
  Classical.choose_spec code.2

noncomputable def emHullTermPatternTypeMap
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) :
    Set.range (emHullTermPattern M' P parameters) →
      RealizedOneTypesOver (L := L') parameters := fun code =>
  ⟨typeOverOf (L := L') parameters
      (fun _ : Fin 1 => emHullTermPatternRepresentative M' P parameters code),
    ⟨fun _ : Fin 1 => emHullTermPatternRepresentative M' P parameters code, rfl⟩⟩

theorem emHullTermPatternTypeMap_surjective
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M'))
    (parameters : Set (emHullModel M' P)) :
    Function.Surjective (emHullTermPatternTypeMap M' P parameters) := by
  rintro ⟨type, tuple, rfl⟩
  let x : emHullModel M' P := tuple 0
  let code : Set.range (emHullTermPattern M' P parameters) :=
    ⟨emHullTermPattern M' P parameters x, ⟨x, rfl⟩⟩
  refine ⟨code, Subtype.ext ?_⟩
  have hpattern :
      emHullTermPattern M' P parameters (emHullTermPatternRepresentative M' P parameters code) =
        emHullTermPattern M' P parameters x := by
    exact emHullTermPatternRepresentative_pattern M' P parameters code
  have htype := emHullTermPattern_eq_imp_typeOverOf_eq M' P parameters
    (emHullTermPatternRepresentative M' P parameters code) x hpattern
  have htuple : tuple = fun _ : Fin 1 => x := by
    funext index
    exact congrArg tuple (Fin.eq_zero index)
  simpa [emHullTermPatternTypeMap, code, htuple] using htype

theorem emHullModel_typeSparse [WellFoundedLT I]
    (hL : L'.card ≤ ℵ₀)
    (M' : Theory.ModelType.{u, v, w'} T')
    (P : Theory.ModelType.{max (max u v) u', v, w'} (emTheory (I := I) M')) :
    IsTypeSparseModel L' (emHullModel M' P) := by
  intro parameters hparameters
  letI : Countable parameters := countable_of_mk_le_aleph0 hparameters
  letI : Countable (emParameterIndexSupport M' P parameters) :=
    (emParameterIndexSupport_countable M' P parameters).to_subtype
  have hfunctions : #(Σ n, (SkolemLanguage L').Functions n) ≤ ℵ₀ :=
    Language.card_functions_sum_skolem₁_le.trans (max_le le_rfl hL)
  letI : Countable (Σ n, (SkolemLanguage L').Functions n) :=
    countable_of_mk_le_aleph0 hfunctions
  have hsurjective := emHullTermPatternTypeMap_surjective M' P parameters
  letI : Countable (RealizedOneTypesOver (L := L') parameters) :=
    hsurjective.countable
  exact Cardinal.mk_le_aleph0

theorem exists_typeSparseModel {L₀ : Language.{0, 0}} {T₀ : L₀.Theory}
    (hL : L₀.card ≤ ℵ₀)
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T₀, Infinite M)
    (M : Theory.ModelType.{0, 0, 0} T₀)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    ∃ S : Theory.ModelType.{0, 0, 0} T₀, #S = κ ∧ IsTypeSparseModel L₀ S := by
  let I₀ := κ.ord.ToType
  letI : Infinite M := hInf M
  obtain ⟨P⟩ := emTheory_isSatisfiable (I := I₀) M
  refine ⟨emHullModel M P, emHullModel_card_eq hL M hκ ?_ P, ?_⟩
  · exact Cardinal.mk_ord_toType κ
  · exact emHullModel_typeSparse hL M P

end EMTheoryDefinition

end Sparse

namespace TypeInvariance

variable {K : Language.{u, v}} {X : Type} {Y : Type}
variable [K.Structure X] [K.Structure Y] [Nonempty X] [Nonempty Y]

noncomputable def realizedOneTypesMap (isomorphism : X ≃[K] Y) (A : Set X) :
    RealizedOneTypesOver (L := K) A →
      RealizedOneTypesOver (L := K) (isomorphism.toElementaryEmbedding '' A) := by
  let embedding := isomorphism.toElementaryEmbedding
  let parameterEquiv :=
    Submission.ModelTheory.ElementaryEmbedding.parameterEquiv embedding A
  intro realizedType
  refine ⟨parameterEquiv.typeEquiv (Fin 1) realizedType.1, ?_⟩
  obtain ⟨tuple, htuple⟩ := realizedType.2
  refine ⟨embedding ∘ tuple, ?_⟩
  rw [← Submission.ModelTheory.ElementaryEmbedding.parameterEquiv_typeOverOf
    embedding A tuple, htuple]

theorem realizedOneTypesMap_injective (isomorphism : X ≃[K] Y) (A : Set X) :
    Function.Injective (realizedOneTypesMap isomorphism A) := by
  intro left right hequal
  apply Subtype.ext
  let parameterEquiv := Submission.ModelTheory.ElementaryEmbedding.parameterEquiv
    isomorphism.toElementaryEmbedding A
  exact (parameterEquiv.typeEquiv (Fin 1)).injective (congrArg Subtype.val hequal)

theorem realizedOneTypesMap_surjective (isomorphism : X ≃[K] Y) (A : Set X) :
    Function.Surjective (realizedOneTypesMap isomorphism A) := by
  let embedding := isomorphism.toElementaryEmbedding
  let parameterEquiv :=
    Submission.ModelTheory.ElementaryEmbedding.parameterEquiv embedding A
  rintro ⟨type, tuple, rfl⟩
  let sourceTuple : Fin 1 → X := isomorphism.symm ∘ tuple
  let sourceType : RealizedOneTypesOver (L := K) A :=
    ⟨typeOverOf (L := K) A sourceTuple, ⟨sourceTuple, rfl⟩⟩
  refine ⟨sourceType, Subtype.ext ?_⟩
  change parameterEquiv.typeEquiv (Fin 1) (typeOverOf (L := K) A sourceTuple) =
    typeOverOf (L := K) (embedding '' A) tuple
  rw [Submission.ModelTheory.ElementaryEmbedding.parameterEquiv_typeOverOf
    embedding A sourceTuple]
  congr 1
  funext index
  exact isomorphism.apply_symm_apply (tuple index)

noncomputable def realizedOneTypesEquiv (isomorphism : X ≃[K] Y) (A : Set X) :
    RealizedOneTypesOver (L := K) A ≃
      RealizedOneTypesOver (L := K) (isomorphism.toElementaryEmbedding '' A) :=
  Equiv.ofBijective (realizedOneTypesMap isomorphism A)
    ⟨realizedOneTypesMap_injective isomorphism A,
      realizedOneTypesMap_surjective isomorphism A⟩

theorem IsTypeRichModel.map_isomorphism
    (isomorphism : X ≃[K] Y) (hrich : IsTypeRichModel K X) :
    IsTypeRichModel K Y := by
  obtain ⟨A, hA, hrichA⟩ := hrich
  let embedding := isomorphism.toElementaryEmbedding
  let parameterEquiv :=
    Submission.ModelTheory.ElementaryEmbedding.parameterEquiv embedding A
  refine ⟨embedding '' A, ?_, ?_⟩
  · rw [← Cardinal.mk_congr parameterEquiv.toEquiv]
    exact hA
  · unfold IsTypeRichOver at hrichA ⊢
    rw [← Cardinal.mk_congr (realizedOneTypesEquiv isomorphism A)]
    exact hrichA

theorem IsTypeSparseModel.map_isomorphism
    (isomorphism : X ≃[K] Y) (hsparse : IsTypeSparseModel K X) :
    IsTypeSparseModel K Y := by
  intro B hB
  let reverse := isomorphism.symm
  let embedding := reverse.toElementaryEmbedding
  let parameterEquiv :=
    Submission.ModelTheory.ElementaryEmbedding.parameterEquiv embedding B
  have hpreimage : #(embedding '' B) ≤ ℵ₀ := by
    rw [← Cardinal.mk_congr parameterEquiv.toEquiv]
    exact hB
  have hbound := hsparse (embedding '' B) hpreimage
  rw [Cardinal.mk_congr (realizedOneTypesEquiv reverse B)]
  exact hbound

theorem typeRich_typeSparse_not_isomorphic
    (hrich : IsTypeRichModel K X) (hsparse : IsTypeSparseModel K Y) :
    ¬Nonempty (X ≃[K] Y) := by
  rintro ⟨isomorphism⟩
  obtain ⟨A, hA, hrichA⟩ := IsTypeRichModel.map_isomorphism isomorphism hrich
  exact (not_lt_of_ge (hsparse A hA)) hrichA

end TypeInvariance

theorem categorical_omegaStable {L₀ : Language.{0, 0}} {T₀ : L₀.Theory}
    (hL : L₀.card ≤ ℵ₀)
    (hInf : ∀ M : Theory.ModelType.{0, 0, 0} T₀, Infinite M)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hcategorical : κ.Categorical T₀) :
    OmegaStable T₀ := by
  by_contra hstable
  obtain ⟨richModel, hrichCard, hrich⟩ :=
    Rich.not_omegaStable_exists_typeRichModel hL hInf hκ hstable
  obtain ⟨sparseModel, hsparseCard, hsparse⟩ :=
    Sparse.exists_typeSparseModel hL hInf richModel hκ
  exact TypeInvariance.typeRich_typeSparse_not_isomorphic hrich hsparse
    (hcategorical richModel sparseModel hrichCard hsparseCard)

end Submission.ModelTheory
