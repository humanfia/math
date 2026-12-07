import Submission.CoordinateKoszulComponents
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

open BigOperators

namespace Submission.Helpers.FaceRing

noncomputable section

universe u

variable {V ι κ : Type u} [Fintype V] [LinearOrder V]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

local instance rowChangeDecidableEqV : DecidableEq V := Classical.decEq V
local instance rowChangeDecidableEqIota : DecidableEq ι := Classical.decEq ι
local instance rowChangeDecidableEqKappa : DecidableEq κ := Classical.decEq κ

/-!
### Exterior-coordinate form of a bigraded Koszul complex

The subset-indexed model used by `bigradedKoszulBoundary` is the coordinate
model of an exterior power tensored with a homogeneous face-ring piece.  This
coordinate-free presentation is convenient for changing the basis of the
parameter rows.
-/

abbrev ParameterExterior (ι : Type u) (p : ℕ) :=
  ⋀[ℚ]^p (ι → ℚ)

abbrev TensorKoszulTerm
    {V : Type u} (K : PreAbstractSimplicialComplex V)
    (ι : Type u) (r p : ℕ) :=
  TensorProduct ℚ (ParameterExterior ι p) (Piece K r)

/-- A coefficient column, regarded as the functional which contracts the
parameter exterior algebra.  The flipped canonical pairing is used so that
dualizing a row-coordinate change gives the required transpose. -/
noncomputable def parameterCoefficientFunctional
    (c : ι → V → ℚ) (v : V) :
    Module.Dual ℚ (ι → ℚ) :=
  (Pi.basisFun ℚ ι).toDualFlip (fun i => c i v)

@[simp]
lemma parameterCoefficientFunctional_basis
    (c : ι → V → ℚ) (v : V) (i : ι) :
    parameterCoefficientFunctional c v (Pi.basisFun ℚ ι i) = c i v := by
  rw [parameterCoefficientFunctional, Module.Basis.toDualFlip_apply,
    Module.Basis.toDual_apply_right, Pi.basisFun_repr]

/-- Contraction by an arbitrary row functional lowers exterior degree by
one. -/
lemma parameterContract_mem_exteriorPower
    (d : Module.Dual ℚ (ι → ℚ)) (p : ℕ)
    (x : ParameterExterior ι (p + 1)) :
    CliffordAlgebra.contractLeft d
        (x : ExteriorAlgebra ℚ (ι → ℚ)) ∈
      ParameterExterior ι p := by
  have hx : (x : ExteriorAlgebra ℚ (ι → ℚ)) ∈
      Submodule.span ℚ
        (Set.range (ExteriorAlgebra.ιMulti ℚ (p + 1))) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]
    exact x.property
  refine Submodule.span_induction
    (p := fun (y : ExteriorAlgebra ℚ (ι → ℚ)) _ =>
      CliffordAlgebra.contractLeft d y ∈ ParameterExterior ι p)
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    obtain ⟨a, rfl⟩ := hy
    rw [CarrierProto.contractLeft_ιMulti_succ]
    apply Submodule.sum_mem
    intro i _hi
    apply Submodule.smul_mem
    exact ExteriorAlgebra.ιMulti_range ℚ p ⟨_, rfl⟩
  · simp
  · intro a b _ha _hb ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro a y _hy hy
    rw [map_smul]
    exact Submodule.smul_mem _ a hy

noncomputable def parameterContract
    (d : Module.Dual ℚ (ι → ℚ)) (p : ℕ) :
    ParameterExterior ι (p + 1) →ₗ[ℚ] ParameterExterior ι p :=
  LinearMap.codRestrict _
    ((CliffordAlgebra.contractLeft d).comp
      (ParameterExterior ι (p + 1)).subtype)
    (parameterContract_mem_exteriorPower d p)

lemma parameterContract_ιMulti
    (d : Module.Dual ℚ (ι → ℚ)) (p : ℕ)
    (a : Fin (p + 1) → (ι → ℚ)) :
    parameterContract d p (exteriorPower.ιMulti ℚ (p + 1) a) =
      ∑ i : Fin (p + 1),
        (((-1 : ℚ) ^ (i : ℕ) * d (a i)) •
          exteriorPower.ιMulti ℚ p
            (fun j => a (i.succAbove j))) := by
  apply Subtype.ext
  rw [show ((parameterContract d p (exteriorPower.ιMulti ℚ (p + 1) a)) :
      ExteriorAlgebra ℚ (ι → ℚ)) =
      CliffordAlgebra.contractLeft d (ExteriorAlgebra.ιMulti ℚ (p + 1) a) from rfl]
  rw [CarrierProto.contractLeft_ιMulti_succ]
  simp [exteriorPower.ιMulti_apply_coe]

/-- The transpose row equivalence associated to a change of coordinates on
coefficient columns. -/
noncomputable def transposeParameterEquiv
    (L : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ)) :
    (κ → ℚ) ≃ₗ[ℚ] (ι → ℚ) :=
  (Pi.basisFun ℚ κ).toDualEquiv ≪≫ₗ
    L.dualMap ≪≫ₗ
      (Pi.basisFun ℚ ι).toDualEquiv.symm

/-- Transposing the column-coordinate change intertwines the contraction
functionals of the two coefficient systems. -/
lemma parameterCoefficientFunctional_transpose
    (c : ι → V → ℚ) (e : κ → V → ℚ)
    (L : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ))
    (hcolumn : ∀ v, (fun k => e k v) = L (fun i => c i v))
    (v : V) (x : κ → ℚ) :
    parameterCoefficientFunctional c v
        (transposeParameterEquiv L x) =
      parameterCoefficientFunctional e v x := by
  change
    ((Pi.basisFun ℚ ι).toDualEquiv
        (transposeParameterEquiv L x)) (fun i => c i v) =
      ((Pi.basisFun ℚ κ).toDualEquiv x) (fun k => e k v)
  rw [show
      (Pi.basisFun ℚ ι).toDualEquiv
          (transposeParameterEquiv L x) =
        L.dualMap ((Pi.basisFun ℚ κ).toDualEquiv x) by
      simp [transposeParameterEquiv]]
  simp [hcolumn v]

/-- An equivalence of row spaces induces an equivalence of every exterior
power. -/
noncomputable def parameterExteriorEquiv
    (L : (κ → ℚ) ≃ₗ[ℚ] (ι → ℚ)) (p : ℕ) :
    ParameterExterior κ p ≃ₗ[ℚ] ParameterExterior ι p :=
  LinearEquiv.ofBijective
    (exteriorPower.map p L.toLinearMap)
    ⟨exteriorPower.map_injective_field L.injective,
      exteriorPower.map_surjective L.surjective⟩

@[simp]
lemma parameterExteriorEquiv_apply
    (L : (κ → ℚ) ≃ₗ[ℚ] (ι → ℚ)) (p : ℕ)
    (x : ParameterExterior κ p) :
    parameterExteriorEquiv L p x = exteriorPower.map p L.toLinearMap x :=
  rfl

/-- Contraction is natural for a linear map when the two functionals agree
after precomposition with that map. -/
lemma parameterContract_natural
    (A : (κ → ℚ) →ₗ[ℚ] (ι → ℚ))
    (dι : Module.Dual ℚ (ι → ℚ))
    (dκ : Module.Dual ℚ (κ → ℚ))
    (hfunctional : ∀ x, dι (A x) = dκ x)
    (p : ℕ) (x : ParameterExterior κ (p + 1)) :
    parameterContract dι p
        (exteriorPower.map (p + 1) A x) =
      exteriorPower.map p A
        (parameterContract dκ p x) := by
  have hmaps :
      (parameterContract dι p).comp
          (exteriorPower.map (p + 1) A) =
        (exteriorPower.map p A).comp
          (parameterContract dκ p) := by
    apply ((Pi.basisFun ℚ κ).exteriorPower (p + 1)).ext
    intro I
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    simp only [LinearMap.comp_apply]
    rw [exteriorPower.map_apply_ιMulti,
      parameterContract_ιMulti, parameterContract_ιMulti,
      map_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [map_smul, exteriorPower.map_apply_ιMulti]
    simp only [Function.comp_apply]
    rw [hfunctional]
    rfl
  exact LinearMap.congr_fun hmaps x

/-- Convert the tensor presentation to the finite subset-coordinate
presentation. -/
noncomputable def tensorKoszulTermEquiv
    (K : PreAbstractSimplicialComplex V) (r p : ℕ) :
    TensorKoszulTerm K ι r p ≃ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K r p :=
  TensorProduct.equivFinsuppOfBasisLeft
      ((Pi.basisFun ℚ ι).exteriorPower p) ≪≫ₗ
    Finsupp.linearEquivFunOnFinite ℚ (Piece K r)
      (Set.powersetCard ι p)

@[simp]
lemma tensorKoszulTermEquiv_tmul_basis
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (I : Set.powersetCard ι p) (x : Piece K r) :
    tensorKoszulTermEquiv K r p
        (((Pi.basisFun ℚ ι).exteriorPower p I) ⊗ₜ[ℚ] x) =
      fun J => if J = I then x else 0 := by
  funext J
  by_cases hJI : J = I
  · subst J
    simp [tensorKoszulTermEquiv, exteriorPower.basis_repr]
  · simp [tensorKoszulTermEquiv, exteriorPower.basis_repr, hJI]

/-- Remove the vertex in a specified ordered position from a wedge index. -/
def dropWedgeIndex {p : ℕ}
    (I : Set.powersetCard ι (p + 1)) (a : Fin (p + 1)) :
    Set.powersetCard ι p :=
  Set.powersetCard.ofFinEmbEquiv
    ((Fin.succAboveOrderEmb a).trans
      (Set.powersetCard.ofFinEmbEquiv.symm I))

lemma dropWedgeIndex_val {p : ℕ}
    (I : Set.powersetCard ι (p + 1)) (a : Fin (p + 1)) :
    (dropWedgeIndex I a : Finset ι) =
      (I : Finset ι).erase
        ((Set.powersetCard.ofFinEmbEquiv.symm I) a) := by
  ext i
  let e : Fin (p + 1) ↪o ι :=
    Set.powersetCard.ofFinEmbEquiv.symm I
  change
    i ∈ Set.powersetCard.ofFinEmbEquiv
        ((Fin.succAboveOrderEmb a).trans e) ↔
      i ∈ (I : Finset ι).erase (e a)
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      exact Fin.succAbove_ne a j (e.injective h)
    · exact
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          I _).mp ⟨a.succAbove j, rfl⟩
  · rintro ⟨hne, hiI⟩
    obtain ⟨j, hj⟩ :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        I i).mpr hiI
    obtain ⟨k, hk⟩ : ∃ k, a.succAbove k = j := by
      apply Fin.exists_succAbove_eq
      intro hja
      apply hne
      rw [← hj, hja]
    exact ⟨k, by change e (a.succAbove k) = i; rw [hk, hj]⟩

lemma dropWedgeIndex_insert {p : ℕ}
    (I : Set.powersetCard ι (p + 1)) (a : Fin (p + 1)) :
    insertWedgeIndex (dropWedgeIndex I a)
        ((Set.powersetCard.ofFinEmbEquiv.symm I) a) (by
          rw [dropWedgeIndex_val]
          simp) =
      I := by
  apply Subtype.ext
  simp only [insertWedgeIndex]
  rw [dropWedgeIndex_val]
  ext j
  simp only [Finset.mem_insert, Finset.mem_erase]
  have hiI :
      (Set.powersetCard.ofFinEmbEquiv.symm I) a ∈ (I : Finset ι) :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      I _).mp ⟨a, rfl⟩
  constructor
  · rintro (rfl | ⟨_, hjI⟩)
    · exact hiI
    · exact hjI
  · intro hjI
    by_cases hji :
        j = (Set.powersetCard.ofFinEmbEquiv.symm I) a
    · exact Or.inl hji
    · exact Or.inr ⟨hji, hjI⟩

lemma dropWedgeIndex_sign {p : ℕ}
    (I : Set.powersetCard ι (p + 1)) (a : Fin (p + 1)) :
    insertWedgeSign (dropWedgeIndex I a)
        ((Set.powersetCard.ofFinEmbEquiv.symm I) a) =
      (-1 : ℚ) ^ (a : ℕ) := by
  have hiRank :
      (((I : Finset ι).filter
          (· < (Set.powersetCard.ofFinEmbEquiv.symm I) a)).card : ℕ) =
        a := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact card_filter_lt_orderEmbOfFin (I : Finset ι) I.2 a
  have hfilter :
      (((I : Finset ι).erase
          ((Set.powersetCard.ofFinEmbEquiv.symm I) a)).filter
          (· < (Set.powersetCard.ofFinEmbEquiv.symm I) a)) =
        (I : Finset ι).filter
          (· < (Set.powersetCard.ofFinEmbEquiv.symm I) a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · rintro ⟨hjI, hji⟩
      exact
        ⟨⟨fun h => by
          subst j
          exact (lt_irrefl _ hji).elim, hjI⟩, hji⟩
  rw [insertWedgeSign, dropWedgeIndex_val, hfilter, hiRank]

lemma dropWedgeIndex_injective {p : ℕ}
    (I : Set.powersetCard ι (p + 1)) :
    Function.Injective (dropWedgeIndex I) := by
  intro a b hab
  by_contra hab'
  let ia := (Set.powersetCard.ofFinEmbEquiv.symm I) a
  let ib := (Set.powersetCard.ofFinEmbEquiv.symm I) b
  have hiab : ia ≠ ib :=
    (Set.powersetCard.ofFinEmbEquiv.symm I).injective.ne hab'
  have hiaI :
      ia ∈ (I : Finset ι) :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      I ia |>.mp ⟨a, rfl⟩
  have hmemB : ia ∈ (dropWedgeIndex I b : Finset ι) := by
    rw [dropWedgeIndex_val]
    exact Finset.mem_erase.mpr ⟨hiab, hiaI⟩
  have hnotA : ia ∉ (dropWedgeIndex I a : Finset ι) := by
    rw [dropWedgeIndex_val]
    simp [ia]
  exact hnotA (by rw [hab]; exact hmemB)

lemma parameterContract_exteriorBasis
    (d : Module.Dual ℚ (ι → ℚ)) (p : ℕ)
    (I : Set.powersetCard ι (p + 1)) :
    parameterContract d p
        ((Pi.basisFun ℚ ι).exteriorPower (p + 1) I) =
      ∑ a : Fin (p + 1),
        (((-1 : ℚ) ^ (a : ℕ) *
              d (Pi.basisFun ℚ ι
                ((Set.powersetCard.ofFinEmbEquiv.symm I) a))) •
          ((Pi.basisFun ℚ ι).exteriorPower p
            (dropWedgeIndex I a))) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rw [parameterContract_ιMulti]
  apply Finset.sum_congr rfl
  intro a _ha
  congr 1
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1
  simp [dropWedgeIndex, Function.comp_def]

/-- A vector supported at one exterior coordinate. -/
def bigradedKoszulAt
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (I : Set.powersetCard ι p) (x : Piece K r) :
    BigradedKoszulTerm (ι := ι) K r p :=
  fun J => if J = I then x else 0

@[simp]
lemma bigradedKoszulAt_apply
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (I J : Set.powersetCard ι p) (x : Piece K r) :
    bigradedKoszulAt K r p I x J =
      if J = I then x else 0 :=
  rfl

lemma insertWedgeIndex_eq_iff_dropWedgeIndex
    {p : ℕ} (I : Set.powersetCard ι (p + 1))
    (J : Set.powersetCard ι p) (i : ι)
    (hi : i ∉ (J : Finset ι)) :
    insertWedgeIndex J i hi = I ↔
      ∃ a : Fin (p + 1),
        (Set.powersetCard.ofFinEmbEquiv.symm I) a = i ∧
          dropWedgeIndex I a = J := by
  constructor
  · intro hJI
    have hiI : i ∈ (I : Finset ι) := by
      have hval := congrArg Subtype.val hJI
      change i ∈ (I : Finset ι)
      rw [← hval]
      simp [insertWedgeIndex]
    let u : ↥(I : Finset ι) := ⟨i, hiI⟩
    let a : Fin (p + 1) :=
      ((I : Finset ι).orderIsoOfFin I.2).symm u
    have hai :
        (Set.powersetCard.ofFinEmbEquiv.symm I) a = i := by
      change (I : Finset ι).orderEmbOfFin I.2 a = i
      exact congrArg Subtype.val
        (((I : Finset ι).orderIsoOfFin I.2).apply_symm_apply u)
    refine ⟨a, hai, ?_⟩
    apply Subtype.ext
    have hval := congrArg Subtype.val hJI
    have hval' :
        insert i (J : Finset ι) = (I : Finset ι) := by
      ext j
      constructor
      · intro hj
        have hj' :
            j ∈ (insertWedgeIndex J i hi : Finset ι) := by
          simpa only [insertWedgeIndex, Finset.mem_insert] using hj
        rw [hJI] at hj'
        exact hj'
      · intro hj
        have hj' :
            j ∈ (insertWedgeIndex J i hi : Finset ι) := by
          rw [hJI]
          exact hj
        simpa only [insertWedgeIndex, Finset.mem_insert] using hj'
    change (dropWedgeIndex I a : Finset ι) = (J : Finset ι)
    rw [dropWedgeIndex_val, hai, ← hval']
    exact Finset.erase_insert hi
  · rintro ⟨a, rfl, rfl⟩
    exact dropWedgeIndex_insert I a

lemma bigradedKoszulBoundary_at
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r p : ℕ) (I : Set.powersetCard ι (p + 1))
    (x : Piece K r) :
    bigradedKoszulBoundary K c r p
        (bigradedKoszulAt K r (p + 1) I x) =
      ∑ a : Fin (p + 1),
        ((-1 : ℚ) ^ (a : ℕ)) •
          bigradedKoszulAt K (r + 1) p
            (dropWedgeIndex I a)
            (mulLinear K
              (c ((Set.powersetCard.ofFinEmbEquiv.symm I) a)) r x) := by
  funext J
  rw [bigradedKoszulBoundary_apply]
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases hex :
      ∃ i, ∃ hi : i ∉ (J : Finset ι),
        insertWedgeIndex J i hi = I
  · obtain ⟨i, hi, hJI⟩ := hex
    obtain ⟨a, hai, hdrop⟩ :=
      (insertWedgeIndex_eq_iff_dropWedgeIndex I J i hi).mp hJI
    rw [Finset.sum_eq_single i]
    · rw [dif_pos hi, bigradedKoszulAt_apply, if_pos hJI]
      rw [Finset.sum_eq_single a]
      · rw [bigradedKoszulAt_apply, if_pos hdrop.symm]
        rw [← hai, ← hdrop, dropWedgeIndex_sign]
      · intro b _hb hba
        have hdropNe : J ≠ dropWedgeIndex I b := by
          intro hJb
          apply hba
          apply dropWedgeIndex_injective I
          exact hJb.symm.trans hdrop.symm
        rw [bigradedKoszulAt_apply, if_neg hdropNe]
        simp
      · simp
    · intro j _hj hji
      by_cases hjOutside : j ∉ (J : Finset ι)
      · have hindexNe :
            insertWedgeIndex J j hjOutside ≠ I := by
          intro hjI
          apply hji
          have hins :
              insertWedgeIndex J i hi =
                insertWedgeIndex J j hjOutside :=
            hJI.trans hjI.symm
          have himem :
              i ∈ (insertWedgeIndex J j hjOutside : Finset ι) := by
            rw [← hins]
            simp [insertWedgeIndex]
          have hor : i = j ∨ i ∈ (J : Finset ι) := by
            simpa only [insertWedgeIndex, Finset.mem_insert] using himem
          exact (hor.resolve_right hi).symm
        rw [dif_pos hjOutside, bigradedKoszulAt_apply,
          if_neg hindexNe, map_zero, smul_zero]
      · rw [dif_neg hjOutside]
    · simp
  · have hleft :
        (∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            mulLinear K (c i) r
              (bigradedKoszulAt K r (p + 1) I x
                (insertWedgeIndex J i hi))
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _hi
      by_cases hi : i ∉ (J : Finset ι)
      · have hindexNe :
            insertWedgeIndex J i hi ≠ I := by
          intro h
          exact hex ⟨i, hi, h⟩
        rw [dif_pos hi, bigradedKoszulAt_apply,
          if_neg hindexNe, map_zero, smul_zero]
      · rw [dif_neg hi]
    rw [hleft]
    symm
    apply Finset.sum_eq_zero
    intro a _ha
    have hdropNe : J ≠ dropWedgeIndex I a := by
      intro hJ
      let i := (Set.powersetCard.ofFinEmbEquiv.symm I) a
      have hi :
          i ∉ (J : Finset ι) := by
        rw [hJ, dropWedgeIndex_val]
        simp [i]
      apply hex
      refine ⟨i, hi, ?_⟩
      subst J
      exact dropWedgeIndex_insert I a
    rw [bigradedKoszulAt_apply, if_neg hdropNe, smul_zero]

/-- The coordinate-free Koszul differential: contract a coefficient
column in the exterior factor and multiply by the corresponding vertex in
the face-ring factor. -/
noncomputable def tensorKoszulBoundary
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r p : ℕ) :
    TensorKoszulTerm K ι r (p + 1) →ₗ[ℚ]
      TensorKoszulTerm K ι (r + 1) p :=
  ∑ v : V,
    TensorProduct.map
      (parameterContract (parameterCoefficientFunctional c v) p)
      (mulVertex K v r)

lemma tensorKoszulBoundary_tmul_basis
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r p : ℕ) (I : Set.powersetCard ι (p + 1))
    (x : Piece K r) :
    tensorKoszulBoundary K c r p
        (((Pi.basisFun ℚ ι).exteriorPower (p + 1) I) ⊗ₜ[ℚ] x) =
      ∑ a : Fin (p + 1),
        ((-1 : ℚ) ^ (a : ℕ)) •
          (((Pi.basisFun ℚ ι).exteriorPower p
              (dropWedgeIndex I a)) ⊗ₜ[ℚ]
            mulLinear K
              (c ((Set.powersetCard.ofFinEmbEquiv.symm I) a)) r x) := by
  simp only [tensorKoszulBoundary, LinearMap.sum_apply,
    TensorProduct.map_tmul, parameterContract_exteriorBasis,
    TensorProduct.sum_tmul, TensorProduct.smul_tmul',
    parameterCoefficientFunctional_basis]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [mulLinear]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro v _hv
  rw [TensorProduct.tmul_smul]
  congr 1
  rw [smul_smul]
  ring_nf

lemma tensorKoszulBoundary_compatibility_basis
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r p : ℕ) (I : Set.powersetCard ι (p + 1))
    (x : Piece K r) :
    tensorKoszulTermEquiv K (r + 1) p
        (tensorKoszulBoundary K c r p
          (((Pi.basisFun ℚ ι).exteriorPower (p + 1) I) ⊗ₜ[ℚ] x)) =
      bigradedKoszulBoundary K c r p
        (tensorKoszulTermEquiv K r (p + 1)
          (((Pi.basisFun ℚ ι).exteriorPower (p + 1) I) ⊗ₜ[ℚ] x)) := by
  have hterm (r' p' : ℕ) (J : Set.powersetCard ι p')
      (y : Piece K r') :
      (tensorKoszulTermEquiv K r' p').toLinearMap
          (((Pi.basisFun ℚ ι).exteriorPower p' J) ⊗ₜ[ℚ] y) =
        bigradedKoszulAt K r' p' J y := by
    exact tensorKoszulTermEquiv_tmul_basis K r' p' J y
  rw [tensorKoszulBoundary_tmul_basis]
  change (tensorKoszulTermEquiv K (r + 1) p).toLinearMap _ =
    bigradedKoszulBoundary K c r p
      ((tensorKoszulTermEquiv K r (p + 1)).toLinearMap _)
  rw [map_sum]
  simp only [map_smul, hterm]
  change
    (∑ a : Fin (p + 1),
        ((-1 : ℚ) ^ (a : ℕ)) •
          bigradedKoszulAt K (r + 1) p
            (dropWedgeIndex I a)
            (mulLinear K
              (c ((Set.powersetCard.ofFinEmbEquiv.symm I) a)) r x)) =
      bigradedKoszulBoundary K c r p
        (bigradedKoszulAt K r (p + 1) I x)
  exact (bigradedKoszulBoundary_at K c r p I x).symm

/-- The exterior tensor differential is exactly the subset-coordinate
differential used in the rest of the submission. -/
lemma tensorKoszulBoundary_compatibility
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r p : ℕ) (x : TensorKoszulTerm K ι r (p + 1)) :
    tensorKoszulTermEquiv K (r + 1) p
        (tensorKoszulBoundary K c r p x) =
      bigradedKoszulBoundary K c r p
        (tensorKoszulTermEquiv K r (p + 1) x) := by
  have hmaps :
      (tensorKoszulTermEquiv K (r + 1) p).toLinearMap.comp
          (tensorKoszulBoundary K c r p) =
        (bigradedKoszulBoundary K c r p).comp
          (tensorKoszulTermEquiv K r (p + 1)).toLinearMap := by
    apply TensorProduct.ext'
    intro w z
    let tz :
        ParameterExterior ι (p + 1) →ₗ[ℚ]
          TensorKoszulTerm K ι r (p + 1) :=
      (TensorProduct.mk ℚ
        (ParameterExterior ι (p + 1)) (Piece K r)).flip z
    have hrow :
        (tensorKoszulTermEquiv K (r + 1) p).toLinearMap.comp
            ((tensorKoszulBoundary K c r p).comp tz) =
          (bigradedKoszulBoundary K c r p).comp
            ((tensorKoszulTermEquiv K r (p + 1)).toLinearMap.comp tz) := by
      apply ((Pi.basisFun ℚ ι).exteriorPower (p + 1)).ext
      intro I
      exact tensorKoszulBoundary_compatibility_basis K c r p I z
    exact LinearMap.congr_fun hrow w
  exact LinearMap.congr_fun hmaps x

/-- The tensor-term equivalence induced by a change of parameter rows. -/
noncomputable def tensorKoszulRowEquiv
    (K : PreAbstractSimplicialComplex V)
    (L : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ))
    (r p : ℕ) :
    TensorKoszulTerm K κ r p ≃ₗ[ℚ]
      TensorKoszulTerm K ι r p :=
  TensorProduct.congr
    (parameterExteriorEquiv (transposeParameterEquiv L) p)
    (LinearEquiv.refl ℚ (Piece K r))

/-- In tensor coordinates, an invertible change of coefficient-column
coordinates is a chain isomorphism. -/
lemma tensorKoszulBoundary_rowChange
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : κ → V → ℚ)
    (L : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ))
    (hcolumn : ∀ v, (fun k => e k v) = L (fun i => c i v))
    (r p : ℕ) (x : TensorKoszulTerm K κ r (p + 1)) :
    tensorKoszulRowEquiv K L (r + 1) p
        (tensorKoszulBoundary K e r p x) =
      tensorKoszulBoundary K c r p
        (tensorKoszulRowEquiv K L r (p + 1) x) := by
  have hmaps :
      (tensorKoszulRowEquiv K L (r + 1) p).toLinearMap.comp
          (tensorKoszulBoundary K e r p) =
        (tensorKoszulBoundary K c r p).comp
          (tensorKoszulRowEquiv K L r (p + 1)).toLinearMap := by
    apply TensorProduct.ext'
    intro w z
    simp only [LinearMap.comp_apply, tensorKoszulBoundary,
      LinearMap.sum_apply, map_sum, TensorProduct.map_tmul,
      tensorKoszulRowEquiv,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    apply Finset.sum_congr rfl
    intro v _hv
    change
      parameterExteriorEquiv (transposeParameterEquiv L) p
            (parameterContract (parameterCoefficientFunctional e v) p w) ⊗ₜ[ℚ]
          mulVertex K v r z =
        parameterContract (parameterCoefficientFunctional c v) p
            (parameterExteriorEquiv (transposeParameterEquiv L) (p + 1) w) ⊗ₜ[ℚ]
          mulVertex K v r z
    rw [parameterExteriorEquiv_apply, parameterExteriorEquiv_apply,
      parameterContract_natural
      (transposeParameterEquiv L).toLinearMap
      (parameterCoefficientFunctional c v)
      (parameterCoefficientFunctional e v)
      (parameterCoefficientFunctional_transpose
        c e L hcolumn v) p w]
  exact LinearMap.congr_fun hmaps x

/-- The row-change equivalence in the original subset-coordinate model. -/
noncomputable def bigradedKoszulRowEquiv
    (K : PreAbstractSimplicialComplex V)
    (L : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ))
    (r p : ℕ) :
    BigradedKoszulTerm (ι := κ) K r p ≃ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K r p :=
  (tensorKoszulTermEquiv K r p).symm ≪≫ₗ
    tensorKoszulRowEquiv K L r p ≪≫ₗ
      tensorKoszulTermEquiv K r p

lemma bigradedKoszulBoundary_rowChange
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : κ → V → ℚ)
    (L : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ))
    (hcolumn : ∀ v, (fun k => e k v) = L (fun i => c i v))
    (r p : ℕ)
    (x : BigradedKoszulTerm (ι := κ) K r (p + 1)) :
    bigradedKoszulRowEquiv K L (r + 1) p
        (bigradedKoszulBoundary K e r p x) =
      bigradedKoszulBoundary K c r p
        (bigradedKoszulRowEquiv K L r (p + 1) x) := by
  let z : TensorKoszulTerm K κ r (p + 1) :=
    (tensorKoszulTermEquiv K r (p + 1)).symm x
  have hx :
      tensorKoszulTermEquiv K r (p + 1) z = x := by
    simp [z]
  have he :
      tensorKoszulTermEquiv K (r + 1) p
          (tensorKoszulBoundary K e r p z) =
        bigradedKoszulBoundary K e r p x := by
    rw [tensorKoszulBoundary_compatibility, hx]
  change
    tensorKoszulTermEquiv K (r + 1) p
        (tensorKoszulRowEquiv K L (r + 1) p
          ((tensorKoszulTermEquiv K (r + 1) p).symm
            (bigradedKoszulBoundary K e r p x))) =
      bigradedKoszulBoundary K c r p
        (tensorKoszulTermEquiv K r (p + 1)
          (tensorKoszulRowEquiv K L r (p + 1) z))
  rw [← he, LinearEquiv.symm_apply_apply,
    tensorKoszulBoundary_rowChange K c e L hcolumn r p z,
    tensorKoszulBoundary_compatibility]

/-- Exactness of a bigraded Koszul segment is invariant under an invertible
change of parameter rows. -/
lemma range_bigradedKoszulBoundary_eq_ker_rowChange
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : κ → V → ℚ)
    (L : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ))
    (hcolumn : ∀ v, (fun k => e k v) = L (fun i => c i v))
    {r p : ℕ}
    (hexact :
      LinearMap.range (bigradedKoszulBoundary K c r (p + 1)) =
        LinearMap.ker (bigradedKoszulBoundary K c (r + 1) p)) :
    LinearMap.range (bigradedKoszulBoundary K e r (p + 1)) =
      LinearMap.ker (bigradedKoszulBoundary K e (r + 1) p) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact bigradedKoszulBoundary_sq K e r p y
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    let E₀ := bigradedKoszulRowEquiv K L r ((p + 1) + 1)
    let E₁ := bigradedKoszulRowEquiv K L (r + 1) (p + 1)
    let E₂ := bigradedKoszulRowEquiv K L (r + 2) p
    have hcycle :
        E₁ x ∈
          LinearMap.ker
            (bigradedKoszulBoundary K c (r + 1) p) := by
      rw [LinearMap.mem_ker]
      have hrow :=
        bigradedKoszulBoundary_rowChange
          K c e L hcolumn (r + 1) p x
      rw [hx, map_zero] at hrow
      exact hrow.symm
    rw [← hexact] at hcycle
    obtain ⟨y, hy⟩ := hcycle
    refine ⟨E₀.symm y, ?_⟩
    apply E₁.injective
    rw [bigradedKoszulBoundary_rowChange
      K c e L hcolumn r (p + 1)]
    rw [E₀.apply_symm_apply]
    exact hy

end

end Submission.Helpers.FaceRing
