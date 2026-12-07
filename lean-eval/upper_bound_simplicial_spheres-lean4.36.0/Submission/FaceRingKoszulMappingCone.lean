import Submission.FaceRingKoszulRowChange
import Submission.FaceRingMultiplication
import Mathlib.Data.Finset.Option
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.Order.WithBot

open BigOperators

namespace Submission.Helpers.FaceRing

noncomputable section

universe u

variable {V ι : Type u} [Fintype V] [LinearOrder V]
  [Fintype ι] [LinearOrder ι]

set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

local instance mappingConeOptionLinearOrder : LinearOrder (Option ι) :=
  WithBot.linearOrder

/-!
### The one-row Koszul mapping cone

For `extendCoefficients c e`, exterior subsets either omit the new
`none` row or contain it.  The two cases identify the extended complex
with the mapping cone of multiplication by `e` on the old complex.
-/

/-- Lift an old exterior index using `Option.some`; the new row is not
present. -/
def liftOptionWedgeIndex {p : ℕ}
    (J : Set.powersetCard ι p) :
  Set.powersetCard (Option ι) p :=
  ⟨(J : Finset ι).map Function.Embedding.some, by
    change ((J : Finset ι).map Function.Embedding.some).card = p
    simpa using J.2⟩

/-- Lift an old exterior index and adjoin the new `Option.none` row. -/
def coneOptionWedgeIndex {p : ℕ}
    (J : Set.powersetCard ι p) :
  Set.powersetCard (Option ι) (p + 1) :=
  ⟨(J : Finset ι).insertNone, by
    change (J : Finset ι).insertNone.card = p + 1
    rw [Finset.card_insertNone, J.2]⟩

@[simp]
lemma none_not_mem_liftOptionWedgeIndex {p : ℕ}
    (J : Set.powersetCard ι p) :
    none ∉ (liftOptionWedgeIndex J : Finset (Option ι)) := by
  simp [liftOptionWedgeIndex]

@[simp]
lemma none_mem_coneOptionWedgeIndex {p : ℕ}
    (J : Set.powersetCard ι p) :
    none ∈ (coneOptionWedgeIndex J : Finset (Option ι)) := by
  simp [coneOptionWedgeIndex]

@[simp]
lemma some_mem_liftOptionWedgeIndex {p : ℕ}
    (J : Set.powersetCard ι p) (i : ι) :
    some i ∈ (liftOptionWedgeIndex J : Finset (Option ι)) ↔
      i ∈ (J : Finset ι) := by
  simp [liftOptionWedgeIndex]

@[simp]
lemma some_mem_coneOptionWedgeIndex {p : ℕ}
    (J : Set.powersetCard ι p) (i : ι) :
    some i ∈ (coneOptionWedgeIndex J : Finset (Option ι)) ↔
      i ∈ (J : Finset ι) := by
  simp [coneOptionWedgeIndex]

/-- Remove `none` from an exterior index known not to contain it. -/
def eraseNoneWedgeOfNotMem {p : ℕ}
    (I : Set.powersetCard (Option ι) p)
    (hI : none ∉ (I : Finset (Option ι))) :
    Set.powersetCard ι p :=
  ⟨(I : Finset (Option ι)).eraseNone, by
    change (I : Finset (Option ι)).eraseNone.card = p
    rw [Finset.card_eraseNone_of_not_mem hI, I.2]⟩

/-- Remove `none` from an exterior index known to contain it. -/
def eraseNoneWedgeOfMem {p : ℕ}
    (I : Set.powersetCard (Option ι) (p + 1))
    (hI : none ∈ (I : Finset (Option ι))) :
    Set.powersetCard ι p :=
  ⟨(I : Finset (Option ι)).eraseNone, by
    change (I : Finset (Option ι)).eraseNone.card = p
    rw [Finset.card_eraseNone_of_mem hI, I.2]
    omega⟩

@[simp]
lemma eraseNoneWedgeOfNotMem_lift {p : ℕ}
    (J : Set.powersetCard ι p) :
    eraseNoneWedgeOfNotMem (liftOptionWedgeIndex J)
        (none_not_mem_liftOptionWedgeIndex J) =
      J := by
  apply Subtype.ext
  simp [eraseNoneWedgeOfNotMem, liftOptionWedgeIndex]

@[simp]
lemma eraseNoneWedgeOfMem_cone {p : ℕ}
    (J : Set.powersetCard ι p) :
    eraseNoneWedgeOfMem (coneOptionWedgeIndex J)
        (none_mem_coneOptionWedgeIndex J) =
      J := by
  apply Subtype.ext
  simp [eraseNoneWedgeOfMem, coneOptionWedgeIndex]

lemma lift_eraseNoneWedgeOfNotMem {p : ℕ}
    (I : Set.powersetCard (Option ι) p)
    (hI : none ∉ (I : Finset (Option ι))) :
    liftOptionWedgeIndex (eraseNoneWedgeOfNotMem I hI) = I := by
  apply Subtype.ext
  rw [show
      ((liftOptionWedgeIndex
        (eraseNoneWedgeOfNotMem I hI) :
          Set.powersetCard (Option ι) p) : Finset (Option ι)) =
        ((I : Finset (Option ι)).eraseNone).map
          Function.Embedding.some by rfl]
  rw [Finset.map_some_eraseNone,
    Finset.erase_eq_of_notMem hI]

lemma cone_eraseNoneWedgeOfMem {p : ℕ}
    (I : Set.powersetCard (Option ι) (p + 1))
    (hI : none ∈ (I : Finset (Option ι))) :
    coneOptionWedgeIndex (eraseNoneWedgeOfMem I hI) = I := by
  apply Subtype.ext
  change
    Finset.insertNone ((I : Finset (Option ι)).eraseNone) =
      (I : Finset (Option ι))
  rw [Finset.insertNone_eraseNone,
    Finset.insert_eq_self.mpr hI]

/-- Embed an old term into the coordinates which omit the new row. -/
noncomputable def optionLiftTerm
    (K : PreAbstractSimplicialComplex V) (r p : ℕ) :
    BigradedKoszulTerm (ι := ι) K r p →ₗ[ℚ]
      BigradedKoszulTerm (ι := Option ι) K r p where
  toFun x I :=
    if hI : none ∉ (I : Finset (Option ι)) then
      x (eraseNoneWedgeOfNotMem I hI)
    else 0
  map_add' x y := by
    funext I
    by_cases hI : none ∈ (I : Finset (Option ι))
    · simp [hI]
    · simp [hI]
  map_smul' a x := by
    funext I
    by_cases hI : none ∈ (I : Finset (Option ι))
    · simp [hI]
    · simp [hI]

/-- Embed an old term into the coordinates which contain the new row. -/
noncomputable def optionConeTerm
    (K : PreAbstractSimplicialComplex V) (r p : ℕ) :
    BigradedKoszulTerm (ι := ι) K r p →ₗ[ℚ]
      BigradedKoszulTerm (ι := Option ι) K r (p + 1) where
  toFun x I :=
    if hI : none ∈ (I : Finset (Option ι)) then
      x (eraseNoneWedgeOfMem I hI)
    else 0
  map_add' x y := by
    funext I
    by_cases hI : none ∈ (I : Finset (Option ι))
    · simp [hI]
    · simp [hI]
  map_smul' a x := by
    funext I
    by_cases hI : none ∈ (I : Finset (Option ι))
    · simp [hI]
    · simp [hI]

@[simp]
lemma optionLiftTerm_lift
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r p)
    (J : Set.powersetCard ι p) :
    optionLiftTerm K r p x (liftOptionWedgeIndex J) = x J := by
  simp [optionLiftTerm]

@[simp]
lemma optionLiftTerm_cone
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1))
    (J : Set.powersetCard ι p) :
    optionLiftTerm K r (p + 1) x (coneOptionWedgeIndex J) = 0 := by
  simp [optionLiftTerm]

@[simp]
lemma optionConeTerm_cone
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r p)
    (J : Set.powersetCard ι p) :
    optionConeTerm K r p x (coneOptionWedgeIndex J) = x J := by
  simp [optionConeTerm]

@[simp]
lemma optionConeTerm_lift
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r p)
    (J : Set.powersetCard ι (p + 1)) :
    optionConeTerm K r p x (liftOptionWedgeIndex J) = 0 := by
  simp [optionConeTerm]

/-- Projection to the coordinates omitting the new row. -/
noncomputable def optionLiftProjection
    (K : PreAbstractSimplicialComplex V) (r p : ℕ) :
    BigradedKoszulTerm (ι := Option ι) K r p →ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K r p where
  toFun x J := x (liftOptionWedgeIndex J)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection to the coordinates containing the new row. -/
noncomputable def optionConeProjection
    (K : PreAbstractSimplicialComplex V) (r p : ℕ) :
    BigradedKoszulTerm (ι := Option ι) K r (p + 1) →ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K r p where
  toFun x J := x (coneOptionWedgeIndex J)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma optionLiftProjection_optionLiftTerm
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r p) :
    optionLiftProjection K r p (optionLiftTerm K r p x) = x := by
  funext J
  simp [optionLiftProjection]

@[simp]
lemma optionConeProjection_optionConeTerm
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r p) :
    optionConeProjection K r p (optionConeTerm K r p x) = x := by
  funext J
  simp [optionConeProjection]

@[simp]
lemma optionLiftProjection_optionConeTerm
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r p) :
    optionLiftProjection K r (p + 1)
        (optionConeTerm K r p x) = 0 := by
  funext J
  simp [optionLiftProjection]

@[simp]
lemma optionConeProjection_optionLiftTerm
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1)) :
    optionConeProjection K r p
        (optionLiftTerm K r (p + 1) x) = 0 := by
  funext J
  simp [optionConeProjection]

lemma optionLift_add_optionCone_eq
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := Option ι) K r (p + 1)) :
    optionLiftTerm K r (p + 1)
        (optionLiftProjection K r (p + 1) x) +
      optionConeTerm K r p
        (optionConeProjection K r p x) =
      x := by
  funext I
  by_cases hI : none ∈ (I : Finset (Option ι))
  · simp [optionLiftTerm, optionConeTerm, optionLiftProjection,
      optionConeProjection, hI, cone_eraseNoneWedgeOfMem]
  · simp [optionLiftTerm, optionConeTerm, optionLiftProjection,
      optionConeProjection, hI, lift_eraseNoneWedgeOfNotMem]

lemma insertWedgeIndex_lift_some {p : ℕ}
    (J : Set.powersetCard ι p) (i : ι)
    (hi : i ∉ (J : Finset ι)) :
    insertWedgeIndex (liftOptionWedgeIndex J) (some i) (by simpa) =
      liftOptionWedgeIndex (insertWedgeIndex J i hi) := by
  apply Subtype.ext
  simp [insertWedgeIndex, liftOptionWedgeIndex, hi]
  rfl

lemma insertWedgeIndex_cone_some {p : ℕ}
    (J : Set.powersetCard ι p) (i : ι)
    (hi : i ∉ (J : Finset ι)) :
    insertWedgeIndex (coneOptionWedgeIndex J) (some i) (by simpa) =
      coneOptionWedgeIndex (insertWedgeIndex J i hi) := by
  apply Subtype.ext
  ext o
  cases o with
  | none => simp [insertWedgeIndex, coneOptionWedgeIndex]
  | some j =>
      simp [insertWedgeIndex, coneOptionWedgeIndex,
        liftOptionWedgeIndex, hi]

lemma insertWedgeIndex_lift_none {p : ℕ}
    (J : Set.powersetCard ι p) :
    insertWedgeIndex (liftOptionWedgeIndex J) none (by simp) =
      coneOptionWedgeIndex J := by
  apply Subtype.ext
  ext o
  cases o with
  | none =>
      simp [insertWedgeIndex, liftOptionWedgeIndex,
        coneOptionWedgeIndex]
  | some i =>
      simp [insertWedgeIndex, liftOptionWedgeIndex,
        coneOptionWedgeIndex]

@[simp]
lemma insertWedgeSign_lift_none {p : ℕ}
    (J : Set.powersetCard ι p) :
    insertWedgeSign (liftOptionWedgeIndex J) none = 1 := by
  rw [insertWedgeSign]
  have hfilter :
      @Finset.filter (Option ι)
          (fun x : Option ι =>
            @LT.lt (Option ι) mappingConeOptionLinearOrder.toLT
              x none)
          (fun x =>
            @LinearOrder.toDecidableLT (Option ι)
              mappingConeOptionLinearOrder x none)
          (liftOptionWedgeIndex J : Finset (Option ι)) = ∅ := by
    ext o
    cases o with
    | none => simp [liftOptionWedgeIndex]
    | some i =>
        simp [liftOptionWedgeIndex]
        intro _
        change (⊥ : WithBot ι) ≤ (i : WithBot ι)
        exact bot_le
  rw [hfilter]
  simp

lemma insertWedgeSign_lift_some {p : ℕ}
    (J : Set.powersetCard ι p) (i : ι) :
    insertWedgeSign (liftOptionWedgeIndex J) (some i) =
      insertWedgeSign J i := by
  rw [insertWedgeSign, insertWedgeSign]
  have hfilter :
      @Finset.filter (Option ι)
          (fun x : Option ι =>
            @LT.lt (Option ι) mappingConeOptionLinearOrder.toLT
              x (some i))
          (fun x =>
            @LinearOrder.toDecidableLT (Option ι)
              mappingConeOptionLinearOrder x (some i))
          (liftOptionWedgeIndex J : Finset (Option ι)) =
        (@Finset.filter ι (fun x : ι => x < i)
            (fun x => LinearOrder.toDecidableLT x i)
            (J : Finset ι)).map Function.Embedding.some := by
    ext o
    cases o with
    | none => simp [liftOptionWedgeIndex]
    | some j =>
        simp [liftOptionWedgeIndex]
        exact fun _ => WithBot.coe_lt_coe
  rw [hfilter, Finset.card_map]

lemma insertWedgeSign_cone_some {p : ℕ}
    (J : Set.powersetCard ι p) (i : ι) :
    insertWedgeSign (coneOptionWedgeIndex J) (some i) =
      -insertWedgeSign J i := by
  have hfilter :
      @Finset.filter (Option ι)
          (fun x : Option ι =>
            @LT.lt (Option ι) mappingConeOptionLinearOrder.toLT
              x (some i))
          (fun x =>
            @LinearOrder.toDecidableLT (Option ι)
              mappingConeOptionLinearOrder x (some i))
          (coneOptionWedgeIndex J : Finset (Option ι)) =
        (@Finset.filter ι (fun x : ι => x < i)
            (fun x => LinearOrder.toDecidableLT x i)
            (J : Finset ι)).insertNone := by
    ext o
    cases o with
    | none =>
        simp [coneOptionWedgeIndex]
        exact WithBot.bot_lt_coe i
    | some j =>
        simp [coneOptionWedgeIndex]
        exact fun _ => WithBot.coe_lt_coe
  rw [insertWedgeSign, insertWedgeSign, hfilter,
    Finset.card_insertNone, pow_succ]
  ring

/-- Equality of extended terms can be checked separately on the two
mapping-cone coordinate families. -/
lemma optionKoszulTerm_ext
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    {x y : BigradedKoszulTerm (ι := Option ι) K r (p + 1)}
    (hlift : ∀ J : Set.powersetCard ι (p + 1),
      x (liftOptionWedgeIndex J) = y (liftOptionWedgeIndex J))
    (hcone : ∀ J : Set.powersetCard ι p,
      x (coneOptionWedgeIndex J) = y (coneOptionWedgeIndex J)) :
    x = y := by
  funext I
  by_cases hI : none ∈ (I : Finset (Option ι))
  · rw [← cone_eraseNoneWedgeOfMem I hI]
    exact hcone _
  · rw [← lift_eraseNoneWedgeOfNotMem I hI]
    exact hlift _

/-- Pointwise action of a linear form on a bigraded Koszul term. -/
noncomputable def bigradedMulLinear
    (K : PreAbstractSimplicialComplex V) (e : V → ℚ)
    (r p : ℕ) :
    BigradedKoszulTerm (ι := ι) K r p →ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K (r + 1) p where
  toFun x I := mulLinear K e r (x I)
  map_add' x y := by
    funext I
    exact map_add _ _ _
  map_smul' a x := by
    funext I
    exact (mulLinear K e r).map_smul a (x I)

@[simp]
lemma bigradedMulLinear_apply
    (K : PreAbstractSimplicialComplex V) (e : V → ℚ)
    (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r p)
    (I : Set.powersetCard ι p) :
    bigradedMulLinear K e r p x I =
      mulLinear K e r (x I) :=
  rfl

/-- The differential preserves the summand omitting the new row. -/
lemma boundary_optionLiftTerm
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : V → ℚ)
    (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1)) :
    bigradedKoszulBoundary K (extendCoefficients c e) r p
        (optionLiftTerm K r (p + 1) x) =
      optionLiftTerm K (r + 1) p
        (bigradedKoszulBoundary K c r p x) := by
  funext I
  by_cases hI : none ∈ (I : Finset (Option ι))
  · rw [bigradedKoszulBoundary_apply]
    have hright :
        optionLiftTerm K (r + 1) p
            (bigradedKoszulBoundary K c r p x) I = 0 := by
      simp [optionLiftTerm, hI]
    rw [hright]
    apply Finset.sum_eq_zero
    intro o _ho
    by_cases hoI : o ∉ (I : Finset (Option ι))
    · rw [dif_pos hoI]
      have hsource :
          none ∈
            (insertWedgeIndex I o hoI :
              Finset (Option ι)) := by
        simp [insertWedgeIndex, hI]
      rw [show
          optionLiftTerm K r (p + 1) x
              (insertWedgeIndex I o hoI) = 0 by
            simp [optionLiftTerm, hsource],
        map_zero, smul_zero]
    · rw [dif_neg hoI]
  · let J := eraseNoneWedgeOfNotMem I hI
    rw [show I = liftOptionWedgeIndex J from
      (lift_eraseNoneWedgeOfNotMem I hI).symm]
    simp only [bigradedKoszulBoundary_apply,
      optionLiftTerm_lift]
    rw [Fintype.sum_option]
    simp only [none_not_mem_liftOptionWedgeIndex, not_false_eq_true,
      dif_pos, insertWedgeSign_lift_none, one_smul,
      insertWedgeIndex_lift_none, optionLiftTerm_cone, map_zero,
      extendCoefficients, zero_add]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases hi : i ∉ (J : Finset ι)
    · simp only [some_mem_liftOptionWedgeIndex, hi,
        not_false_eq_true, dif_pos, extendCoefficients]
      rw [insertWedgeSign_lift_some,
        insertWedgeIndex_lift_some,
        optionLiftTerm_lift]
    · simp [hi]

/-- The differential on the summand containing the new row is the
mapping-cone formula: multiplication by the new form on the first
summand, minus the old differential on the second. -/
lemma boundary_optionConeTerm
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : V → ℚ)
    (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1)) :
    bigradedKoszulBoundary K (extendCoefficients c e) r (p + 1)
        (optionConeTerm K r (p + 1) x) =
      optionLiftTerm K (r + 1) (p + 1)
          (bigradedMulLinear K e r (p + 1) x) -
        optionConeTerm K (r + 1) p
          (bigradedKoszulBoundary K c r p x) := by
  apply optionKoszulTerm_ext K (r + 1) (p := p)
  · intro J
    rw [bigradedKoszulBoundary_apply]
    rw [Fintype.sum_option]
    simp only [none_not_mem_liftOptionWedgeIndex, not_false_eq_true,
      dif_pos, insertWedgeSign_lift_none, one_smul,
      insertWedgeIndex_lift_none, extendCoefficients,
      optionConeTerm_cone, optionLiftTerm_lift,
      bigradedMulLinear_apply, optionConeTerm_lift, sub_zero,
      Pi.sub_apply]
    rw [add_eq_left]
    apply Finset.sum_eq_zero
    intro i _hi
    by_cases hi : i ∉ (J : Finset ι)
    · simp only [some_mem_liftOptionWedgeIndex, hi,
        not_false_eq_true, dif_pos, extendCoefficients]
      rw [insertWedgeIndex_lift_some,
        optionConeTerm_lift, map_zero, smul_zero]
      exact hi
    · simp [hi]
  · intro J
    rw [bigradedKoszulBoundary_apply]
    rw [Fintype.sum_option]
    simp only [none_mem_coneOptionWedgeIndex, not_true_eq_false,
      dif_neg, zero_add, optionLiftTerm_cone,
      optionConeTerm_cone, zero_sub, Pi.sub_apply]
    rw [bigradedKoszulBoundary_apply]
    rw [dif_neg (by simp : ¬ False), zero_add]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases hi : i ∉ (J : Finset ι)
    · simp only [some_mem_coneOptionWedgeIndex, hi,
        not_false_eq_true, dif_pos, extendCoefficients]
      rw [insertWedgeSign_cone_some,
        insertWedgeIndex_cone_some,
        optionConeTerm_cone, neg_smul]
    · simp [hi]

/-- Exactness of the extended complex one homological degree higher makes
multiplication by the new row injective on old homology.  This elementwise
form avoids introducing a separate quotient-space definition. -/
lemma mem_range_of_bigradedMulLinear_mem_range
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : V → ℚ)
    {r p : ℕ}
    (hexact :
      LinearMap.range
          (bigradedKoszulBoundary K (extendCoefficients c e)
            r (p + 2)) =
        LinearMap.ker
          (bigradedKoszulBoundary K (extendCoefficients c e)
            (r + 1) (p + 1)))
    (x : BigradedKoszulTerm (ι := ι) K (r + 1) (p + 1))
    (hx :
      bigradedKoszulBoundary K c (r + 1) p x = 0)
    (hmul :
      bigradedMulLinear K e (r + 1) (p + 1) x ∈
        LinearMap.range
          (bigradedKoszulBoundary K c (r + 1) (p + 1))) :
    x ∈ LinearMap.range
      (bigradedKoszulBoundary K c r (p + 1)) := by
  obtain ⟨z, hz⟩ := hmul
  let y :
      BigradedKoszulTerm (ι := Option ι) K (r + 1) (p + 2) :=
    optionLiftTerm K (r + 1) (p + 2) z -
      optionConeTerm K (r + 1) (p + 1) x
  have hycycle :
      y ∈ LinearMap.ker
        (bigradedKoszulBoundary K (extendCoefficients c e)
          (r + 1) (p + 1)) := by
    rw [LinearMap.mem_ker]
    dsimp only [y]
    rw [map_sub, boundary_optionLiftTerm,
      boundary_optionConeTerm, hz, hx, map_zero]
    simp
  rw [← hexact] at hycycle
  obtain ⟨w, hw⟩ := hycycle
  let a :
      BigradedKoszulTerm (ι := ι) K r (p + 3) :=
    optionLiftProjection K r (p + 3) w
  let b :
      BigradedKoszulTerm (ι := ι) K r (p + 2) :=
    optionConeProjection K r (p + 2) w
  have hwdecomp :
      optionLiftTerm K r (p + 3) a +
          optionConeTerm K r (p + 2) b =
        w := by
    exact optionLift_add_optionCone_eq K r (p + 2) w
  have hboundary := congrArg
    (optionConeProjection K (r + 1) (p + 1))
    (show
      bigradedKoszulBoundary K (extendCoefficients c e)
          r (p + 2)
          (optionLiftTerm K r (p + 3) a +
            optionConeTerm K r (p + 2) b) =
        y by
      rw [hwdecomp, hw])
  dsimp only [y] at hboundary
  simp only [map_add, boundary_optionLiftTerm,
    boundary_optionConeTerm, map_sub,
    optionConeProjection_optionLiftTerm,
    optionConeProjection_optionConeTerm,
    map_zero, zero_add, zero_sub] at hboundary
  exact ⟨b, neg_injective hboundary⟩

/-! ### Parameter rows act trivially on Koszul homology -/

/-- Regrade an exterior power along an equality of degrees. -/
noncomputable def regradeParameterExterior {p q : ℕ}
    (h : p = q) :
    ParameterExterior ι p ≃ₗ[ℚ] ParameterExterior ι q := by
  subst q
  exact LinearEquiv.refl ℚ _

@[simp]
lemma regradeParameterExterior_rfl {p : ℕ}
    (x : ParameterExterior ι p) :
    regradeParameterExterior (ι := ι) rfl x = x :=
  rfl

@[simp]
lemma regradeParameterExterior_coe {p q : ℕ}
    (h : p = q) (x : ParameterExterior ι p) :
    ((regradeParameterExterior (ι := ι) h x :
        ParameterExterior ι q) :
      ExteriorAlgebra ℚ (ι → ℚ)) =
      (x : ExteriorAlgebra ℚ (ι → ℚ)) := by
  subst q
  rfl

/-- The degree-one exterior vector corresponding to one parameter row. -/
noncomputable def parameterExteriorGenerator (i : ι) :
    ParameterExterior ι 1 := by
  let b : ι → ℚ := Pi.basisFun ℚ ι i
  refine
    ⟨ExteriorAlgebra.ι ℚ b, ?_⟩
  have hone :
      ExteriorAlgebra.ι ℚ b =
        ExteriorAlgebra.ιMulti ℚ 1 (fun _ => b) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rw [hone]
  exact ExteriorAlgebra.ιMulti_range ℚ 1 ⟨_, rfl⟩

@[simp]
lemma parameterExteriorGenerator_coe (i : ι) :
    ((parameterExteriorGenerator i :
        ParameterExterior ι 1) :
      ExteriorAlgebra ℚ (ι → ℚ)) =
      ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ ι i) :=
  rfl

/-- Exterior multiplication by a parameter generator. -/
noncomputable def parameterWedge
    (i : ι) (p : ℕ) :
    ParameterExterior ι p →ₗ[ℚ]
      ParameterExterior ι (p + 1) :=
  (regradeParameterExterior (ι := ι)
      (show 1 + p = p + 1 by omega)).toLinearMap.comp
    ((DirectSum.gMulLHom ℚ
      (fun q : ℕ => ParameterExterior ι q))
      (parameterExteriorGenerator i))

@[simp]
lemma parameterWedge_coe
    (i : ι) (p : ℕ) (x : ParameterExterior ι p) :
    ((parameterWedge i p x :
        ParameterExterior ι (p + 1)) :
      ExteriorAlgebra ℚ (ι → ℚ)) =
      ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ ι i) *
        (x : ExteriorAlgebra ℚ (ι → ℚ)) := by
  simp [parameterWedge, SetLike.coe_gMul]

/-- Contraction and exterior multiplication satisfy the usual Cartan
homotopy identity. -/
lemma parameterContract_wedge_add
    (d : Module.Dual ℚ (ι → ℚ))
    (i : ι) (p : ℕ)
    (x : ParameterExterior ι (p + 1)) :
    parameterContract d (p + 1)
        (parameterWedge i (p + 1) x) +
      parameterWedge i p (parameterContract d p x) =
        d (Pi.basisFun ℚ ι i) • x := by
  apply Subtype.ext
  change
    CliffordAlgebra.contractLeft d
        ((parameterWedge i (p + 1) x).1) +
      (parameterWedge i p (parameterContract d p x)).1 =
      d (Pi.basisFun ℚ ι i) • x.1
  rw [parameterWedge_coe, parameterWedge_coe]
  change
    CliffordAlgebra.contractLeft d
        (ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ ι i) * x.1) +
      ExteriorAlgebra.ι ℚ (Pi.basisFun ℚ ι i) *
        CliffordAlgebra.contractLeft d x.1 =
      d (Pi.basisFun ℚ ι i) • x.1
  rw [CliffordAlgebra.contractLeft_ι_mul]
  module

/-- Wedge a chosen row into the exterior factor of a tensor Koszul
term. -/
noncomputable def tensorRowHomotopy
    (K : PreAbstractSimplicialComplex V)
    (i : ι) (r p : ℕ) :
    TensorKoszulTerm K ι r p →ₗ[ℚ]
      TensorKoszulTerm K ι r (p + 1) :=
  TensorProduct.map (parameterWedge i p)
    (LinearMap.id (R := ℚ) (M := Piece K r))

/-- The tensor-coordinate differential and row insertion give a chain
homotopy from multiplication by that row to zero. -/
lemma tensorBoundary_rowHomotopy
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (i : ι)
    (r p : ℕ)
    (x : TensorKoszulTerm K ι r (p + 1)) :
    tensorKoszulBoundary K c r (p + 1)
        (tensorRowHomotopy K i r (p + 1) x) +
      tensorRowHomotopy K i (r + 1) p
        (tensorKoszulBoundary K c r p x) =
      TensorProduct.map
        (LinearMap.id (R := ℚ)
          (M := ParameterExterior ι (p + 1)))
        (mulLinear K (c i) r) x := by
  induction x using TensorProduct.induction_on with
  | zero =>
      simp
  | add x y hx hy =>
      simp only [map_add]
      rw [← hx, ← hy]
      abel
  | tmul w z =>
      simp only [tensorRowHomotopy, TensorProduct.map_tmul,
        LinearMap.id_apply, tensorKoszulBoundary,
        LinearMap.sum_apply, map_sum]
      rw [← Finset.sum_add_distrib]
      rw [mulLinear, LinearMap.sum_apply,
        TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro v _hv
      rw [← TensorProduct.add_tmul,
        parameterContract_wedge_add]
      rw [parameterCoefficientFunctional_basis]
      exact TensorProduct.smul_tmul _ _ _

set_option synthInstance.maxHeartbeats 200000 in
/-- Applying a linear map in the face-ring factor commutes with the
tensor-to-coordinate equivalence. -/
lemma tensorKoszulTermEquiv_map_right
    (K : PreAbstractSimplicialComplex V)
    {r s p : ℕ} (f : Piece K r →ₗ[ℚ] Piece K s)
    (x : TensorKoszulTerm K ι r p) :
    tensorKoszulTermEquiv K s p
        (TensorProduct.map
          (LinearMap.id (R := ℚ)
            (M := ParameterExterior ι p)) f x) =
      fun I => f (tensorKoszulTermEquiv K r p x I) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      funext I
      simp
  | add x y hx hy =>
      simp only [map_add, hx, hy]
      funext I
      simp
  | tmul w z =>
      let lhs :
          ParameterExterior ι p →ₗ[ℚ]
            BigradedKoszulTerm (ι := ι) K s p :=
        (tensorKoszulTermEquiv K s p).toLinearMap.comp
          ((TensorProduct.mk ℚ
            (ParameterExterior ι p) (Piece K s)).flip (f z))
      let rhs :
          ParameterExterior ι p →ₗ[ℚ]
            BigradedKoszulTerm (ι := ι) K s p :=
        {
        toFun w J :=
          f (tensorKoszulTermEquiv K r p (w ⊗ₜ[ℚ] z) J)
        map_add' w₁ w₂ := by
          funext J
          change
            f (tensorKoszulTermEquiv K r p
                ((w₁ + w₂) ⊗ₜ[ℚ] z) J) =
              f (tensorKoszulTermEquiv K r p
                  (w₁ ⊗ₜ[ℚ] z) J) +
                f (tensorKoszulTermEquiv K r p
                  (w₂ ⊗ₜ[ℚ] z) J)
          rw [TensorProduct.add_tmul, map_add, Pi.add_apply, map_add]
        map_smul' a w := by
          funext J
          change
            f (tensorKoszulTermEquiv K r p
                ((a • w) ⊗ₜ[ℚ] z) J) =
              a • f (tensorKoszulTermEquiv K r p
                (w ⊗ₜ[ℚ] z) J)
          rw [← TensorProduct.smul_tmul', map_smul,
            Pi.smul_apply, map_smul] }
      have hmaps : lhs = rhs := by
        apply ((Pi.basisFun ℚ ι).exteriorPower p).ext
        intro I
        change
          tensorKoszulTermEquiv K s p
              (((Pi.basisFun ℚ ι).exteriorPower p I) ⊗ₜ[ℚ]
                f z) =
            fun J =>
              f (tensorKoszulTermEquiv K r p
                (((Pi.basisFun ℚ ι).exteriorPower p I) ⊗ₜ[ℚ]
                  z) J)
        rw [tensorKoszulTermEquiv_tmul_basis,
          tensorKoszulTermEquiv_tmul_basis]
        funext J
        by_cases hJI : J = I
        · subst J
          simp
        · simp [hJI]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      exact LinearMap.congr_fun hmaps w

/-- In subset coordinates, multiplication by an existing parameter row
is a boundary on every cycle. -/
lemma bigradedMulLinear_mem_range_of_cycle
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (i : ι)
    {r p : ℕ}
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1))
    (hx : bigradedKoszulBoundary K c r p x = 0) :
    bigradedMulLinear K (c i) r (p + 1) x ∈
      LinearMap.range
        (bigradedKoszulBoundary K c r (p + 1)) := by
  let z : TensorKoszulTerm K ι r (p + 1) :=
    (tensorKoszulTermEquiv K r (p + 1)).symm x
  let y : BigradedKoszulTerm (ι := ι) K r (p + 2) :=
    tensorKoszulTermEquiv K r (p + 2)
      (tensorRowHomotopy K i r (p + 1) z)
  refine ⟨y, ?_⟩
  have hz :
      tensorKoszulBoundary K c r p z = 0 := by
    rw [← (tensorKoszulTermEquiv K (r + 1) p).map_eq_zero_iff,
      tensorKoszulBoundary_compatibility]
    simpa [z] using hx
  have hhomotopy := tensorBoundary_rowHomotopy K c i r p z
  rw [hz] at hhomotopy
  simp only [map_zero, add_zero] at hhomotopy
  dsimp only [y]
  rw [← tensorKoszulBoundary_compatibility]
  rw [hhomotopy, tensorKoszulTermEquiv_map_right]
  funext I
  simp [bigradedMulLinear, z]

/-! ### Homogeneous action and annihilation by the parameter ideal -/

/-- Regrade the polynomial degree of a bigraded term. -/
noncomputable def regradeBigradedKoszulTerm
    (K : PreAbstractSimplicialComplex V)
    {r s p : ℕ} (h : r = s) :
    BigradedKoszulTerm (ι := ι) K r p ≃ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K s p := by
  subst s
  exact LinearEquiv.refl ℚ _

@[simp]
lemma regradeBigradedKoszulTerm_rfl
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ}
    (x : BigradedKoszulTerm (ι := ι) K r p) :
    regradeBigradedKoszulTerm K rfl x = x :=
  rfl

@[simp]
lemma regradeBigradedKoszulTerm_apply
    (K : PreAbstractSimplicialComplex V)
    {r s p : ℕ} (h : r = s)
    (x : BigradedKoszulTerm (ι := ι) K r p)
    (I : Set.powersetCard ι p) :
    regradeBigradedKoszulTerm K h x I =
      regradePiece K h (x I) := by
  subst s
  rfl

lemma mulVertex_regradePiece
    (K : PreAbstractSimplicialComplex V) (v : V)
    {q s : ℕ} (h : q = s) (x : Piece K q) :
    mulVertex K v s (regradePiece K h x) =
      regradePiece K (congrArg (· + 1) h)
        (mulVertex K v q x) := by
  subst s
  rfl

lemma regradePiece_trans
    (K : PreAbstractSimplicialComplex V)
    {q s t : ℕ} (h : q = s) (k : s = t)
    (x : Piece K q) :
    regradePiece K k (regradePiece K h x) =
      regradePiece K (h.trans k) x := by
  subst s
  subst t
  rfl

/-- A homogeneous face-ring element acts coordinatewise on a Koszul
term. -/
noncomputable def bigradedPieceAction
    (K : PreAbstractSimplicialComplex V)
    (q r p : ℕ) :
    Piece K q →ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K r p →ₗ[ℚ]
        BigradedKoszulTerm (ι := ι) K (q + r) p where
  toFun z :=
    { toFun := fun x I => pieceMul K q r z (x I)
      map_add' := fun x y => by
        funext I
        exact pieceMul_add_right K q r z (x I) (y I)
      map_smul' := fun a x => by
        funext I
        exact pieceMul_smul_right K q r a z (x I) }
  map_add' z w := by
    apply LinearMap.ext
    intro x
    funext I
    exact pieceMul_add_left K q r z w (x I)
  map_smul' a z := by
    apply LinearMap.ext
    intro x
    funext I
    exact pieceMul_smul_left K q r a z (x I)

@[simp]
lemma bigradedPieceAction_apply
    (K : PreAbstractSimplicialComplex V)
    (q r p : ℕ) (z : Piece K q)
    (x : BigradedKoszulTerm (ι := ι) K r p)
    (I : Set.powersetCard ι p) :
    bigradedPieceAction K q r p z x I =
      pieceMul K q r z (x I) :=
  rfl

/-- Homogeneous face-ring action commutes with the Koszul differential. -/
lemma boundary_bigradedPieceAction
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ)
    {q r p : ℕ} (hq : 0 < q)
    (z : Piece K q)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1)) :
    bigradedKoszulBoundary K c (q + r) p
        (bigradedPieceAction K q r (p + 1) z x) =
      regradeBigradedKoszulTerm K
        (show q + (r + 1) = (q + r) + 1 by omega)
        (bigradedPieceAction K q (r + 1) p z
          (bigradedKoszulBoundary K c r p x)) := by
  funext J
  rw [bigradedKoszulBoundary_apply,
    regradeBigradedKoszulTerm_apply,
    bigradedPieceAction_apply,
    bigradedKoszulBoundary_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hi : i ∉ (J : Finset ι)
  · simp only [dif_pos hi, pieceMul_smul_right, map_smul,
      bigradedPieceAction_apply]
    congr 1
    exact
      (regrade_pieceMul_mulLinear_right K hq
        (c i) z (x (insertWedgeIndex J i hi))).symm
  · simp [hi]

/-- Multiplying a cycle by a positive-degree homogeneous element again
gives a cycle. -/
lemma bigradedPieceAction_cycle
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ)
    {q r p : ℕ} (hq : 0 < q)
    (z : Piece K q)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1))
    (hx : bigradedKoszulBoundary K c r p x = 0) :
    bigradedKoszulBoundary K c (q + r) p
        (bigradedPieceAction K q r (p + 1) z x) = 0 := by
  rw [boundary_bigradedPieceAction K c hq z x,
    hx, map_zero, map_zero]

/-- Action by a homogeneous element in the parameter ideal is a boundary
on every cycle. -/
lemma regradedPieceAction_mem_range_of_mem_linearRelations
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ)
    {d r p : ℕ} (hd : 0 < d)
    (z : Piece K (d + 1))
    (hz : z ∈ linearRelations K c d)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1))
    (hx : bigradedKoszulBoundary K c r p x = 0) :
    regradeBigradedKoszulTerm K
        (show (d + 1) + r = (d + r) + 1 by omega)
        (bigradedPieceAction K (d + 1) r (p + 1) z x) ∈
      LinearMap.range
        (bigradedKoszulBoundary K c (d + r) (p + 1)) := by
  let A :
      Piece K (d + 1) →ₗ[ℚ]
        BigradedKoszulTerm (ι := ι) K ((d + r) + 1) (p + 1) :=
    (regradeBigradedKoszulTerm K
      (show (d + 1) + r = (d + r) + 1 by omega)).toLinearMap.comp
        ((bigradedPieceAction K (d + 1) r (p + 1)).flip x)
  have hle :
      linearRelations K c d ≤
        (LinearMap.range
          (bigradedKoszulBoundary K c (d + r) (p + 1))).comap A := by
    rw [linearRelations]
    apply iSup_le
    intro i
    rintro _ ⟨u, rfl⟩
    let xu :
        BigradedKoszulTerm (ι := ι) K (d + r) (p + 1) :=
      bigradedPieceAction K d r (p + 1) u x
    have hxucycle :
        bigradedKoszulBoundary K c (d + r) p xu = 0 :=
      bigradedPieceAction_cycle K c hd u x hx
    have hrow :=
      bigradedMulLinear_mem_range_of_cycle
        K c i xu hxucycle
    change
      A (mulLinear K (c i) d u) ∈
        LinearMap.range
          (bigradedKoszulBoundary K c (d + r) (p + 1))
    have hA :
        A (mulLinear K (c i) d u) =
          bigradedMulLinear K (c i) (d + r) (p + 1) xu := by
      funext J
      change
        regradeBigradedKoszulTerm K
            (show (d + 1) + r = (d + r) + 1 by omega)
            (bigradedPieceAction K (d + 1) r (p + 1)
              (mulLinear K (c i) d u) x) J =
          bigradedMulLinear K (c i) (d + r) (p + 1) xu J
      simp only [A, xu, LinearMap.comp_apply,
        regradeBigradedKoszulTerm_apply,
        bigradedPieceAction_apply, bigradedMulLinear_apply]
      exact regrade_pieceMul_mulLinear_left
        K hd (c i) u (x J)
    rw [hA]
    exact hrow
  exact hle hz

/-! ### Nilpotence and descent of exactness -/

/-- The base index after `N` degree-one multiplications.  Keeping this
recursive normal form makes all successive mapping-cone types
definitionally aligned. -/
def iterationBase (r : ℕ) : ℕ → ℕ
  | 0 => r
  | N + 1 => iterationBase r N + 1

@[simp]
lemma iterationBase_zero (r : ℕ) :
    iterationBase r 0 = r :=
  rfl

@[simp]
lemma iterationBase_succ (r N : ℕ) :
    iterationBase r (N + 1) = iterationBase r N + 1 :=
  rfl

lemma iterationBase_eq_add (r N : ℕ) :
    iterationBase r N = r + N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [iterationBase_succ, ih]
      omega

/-- Iterate pointwise multiplication by one linear form, starting in
positive polynomial degree `r + 1`. -/
noncomputable def iteratedBigradedMulLinear
    (K : PreAbstractSimplicialComplex V) (e : V → ℚ)
    (p : ℕ) :
    (N r : ℕ) →
      BigradedKoszulTerm (ι := ι) K (r + 1) p →ₗ[ℚ]
        BigradedKoszulTerm (ι := ι) K
          (iterationBase r N + 1) p
  | 0, _r => LinearMap.id
  | N + 1, r =>
      (bigradedMulLinear K e
        (iterationBase r N + 1) p).comp
          (iteratedBigradedMulLinear K e p N r)

@[simp]
lemma iteratedBigradedMulLinear_zero
    (K : PreAbstractSimplicialComplex V) (e : V → ℚ)
    (p r : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K (r + 1) p) :
    iteratedBigradedMulLinear K e p 0 r x = x :=
  rfl

@[simp]
lemma iteratedBigradedMulLinear_succ
    (K : PreAbstractSimplicialComplex V) (e : V → ℚ)
    (p N r : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K (r + 1) p) :
    iteratedBigradedMulLinear K e p (N + 1) r x =
      bigradedMulLinear K e (iterationBase r N + 1) p
        (iteratedBigradedMulLinear K e p N r x) :=
  rfl

/-- Pointwise multiplication by an arbitrary linear form is a chain
map. -/
lemma boundary_bigradedMulLinear
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : V → ℚ)
    (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1)) :
    bigradedKoszulBoundary K c (r + 1) p
        (bigradedMulLinear K e r (p + 1) x) =
      bigradedMulLinear K e (r + 1) p
        (bigradedKoszulBoundary K c r p x) := by
  funext J
  rw [bigradedKoszulBoundary_apply,
    bigradedMulLinear_apply,
    bigradedKoszulBoundary_apply,
    map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hi : i ∉ (J : Finset ι)
  · simp only [dif_pos hi, map_smul, bigradedMulLinear_apply]
    congr 1
    exact LinearMap.congr_fun
      (mulLinear_comm K (c i) e r)
      (x (insertWedgeIndex J i hi))
  · simp [hi]

/-- Every iterate of a linear form carries cycles to cycles. -/
lemma iteratedBigradedMulLinear_cycle
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : V → ℚ)
    {r p : ℕ}
    (x : BigradedKoszulTerm (ι := ι) K (r + 1) (p + 1))
    (hx : bigradedKoszulBoundary K c (r + 1) p x = 0) :
    ∀ N,
      bigradedKoszulBoundary K c
          (iterationBase r N + 1) p
          (iteratedBigradedMulLinear K e (p + 1) N r x) = 0 := by
  intro N
  induction N with
  | zero =>
      change
        bigradedKoszulBoundary K c (r + 1) p
            ((LinearMap.id :
              BigradedKoszulTerm (ι := ι) K (r + 1) (p + 1) →ₗ[ℚ]
                BigradedKoszulTerm (ι := ι) K (r + 1) (p + 1)) x) = 0
      rw [LinearMap.id_apply]
      exact hx
  | succ N ih =>
      change
        bigradedKoszulBoundary K c
            (iterationBase r N + 1 + 1) p
            (bigradedMulLinear K e
              (iterationBase r N + 1) (p + 1)
              (iteratedBigradedMulLinear K e
                (p + 1) N r x)) = 0
      rw [boundary_bigradedMulLinear, ih, map_zero]

/-- If the extended complex is exact one degree higher in every
polynomial degree, boundaryhood of one iterate descends all the way to
the original cycle. -/
lemma mem_range_of_iteratedMulLinear_mem_range
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (e : V → ℚ)
    {r p : ℕ}
    (hexact : ∀ s,
      LinearMap.range
          (bigradedKoszulBoundary K (extendCoefficients c e)
            s (p + 2)) =
        LinearMap.ker
          (bigradedKoszulBoundary K (extendCoefficients c e)
            (s + 1) (p + 1)))
    (x : BigradedKoszulTerm (ι := ι) K (r + 1) (p + 1))
    (hx : bigradedKoszulBoundary K c (r + 1) p x = 0) :
    ∀ N,
      iteratedBigradedMulLinear K e (p + 1) N r x ∈
          LinearMap.range
            (bigradedKoszulBoundary K c
              (iterationBase r N) (p + 1)) →
        x ∈ LinearMap.range
          (bigradedKoszulBoundary K c r (p + 1)) := by
  intro N
  induction N with
  | zero =>
      intro h
      change
        x ∈ LinearMap.range
          (bigradedKoszulBoundary K c r (p + 1)) at h
      exact h
  | succ N ih =>
      intro hsucc
      let y :=
        iteratedBigradedMulLinear K e (p + 1) N r x
      have hycycle :
          bigradedKoszulBoundary K c
              (iterationBase r N + 1) p y = 0 :=
        iteratedBigradedMulLinear_cycle K c e x hx N
      have hmul :
          bigradedMulLinear K e
              (iterationBase r N + 1) (p + 1) y ∈
            LinearMap.range
              (bigradedKoszulBoundary K c
                (iterationBase r N + 1) (p + 1)) := by
        change
          bigradedMulLinear K e
              (iterationBase r N + 1) (p + 1) y ∈
            LinearMap.range
              (bigradedKoszulBoundary K c
                (iterationBase r N + 1) (p + 1)) at hsucc
        exact hsucc
      have hy :
          y ∈ LinearMap.range
            (bigradedKoszulBoundary K c
              (iterationBase r N) (p + 1)) :=
        mem_range_of_bigradedMulLinear_mem_range
          K c e (hexact (iterationBase r N)) y hycycle hmul
      exact ih hy

/-- Positive powers of an active vertex in the homogeneous face ring. -/
noncomputable def vertexPowerElement
    (K : PreAbstractSimplicialComplex V)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces) :
    (N : ℕ) → Piece K (N + 1)
  | 0 => Finsupp.single (vertexMonomial K v hv) 1
  | N + 1 => mulVertex K v (N + 1)
      (vertexPowerElement K v hv N)

@[simp]
lemma vertexPowerElement_zero
    (K : PreAbstractSimplicialComplex V)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces) :
    vertexPowerElement K v hv 0 =
      Finsupp.single (vertexMonomial K v hv) 1 :=
  rfl

@[simp]
lemma vertexPowerElement_succ
    (K : PreAbstractSimplicialComplex V)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces)
    (N : ℕ) :
    vertexPowerElement K v hv (N + 1) =
      mulVertex K v (N + 1)
        (vertexPowerElement K v hv N) :=
  rfl

/-- Iterating the coordinate linear form is multiplication by the
corresponding homogeneous vertex power. -/
lemma iterated_coordinate_eq_vertexPowerAction
    (K : PreAbstractSimplicialComplex V)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces)
    (p N r : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K (r + 1) p) :
    iteratedBigradedMulLinear K
        (coordinateCoefficients v) p (N + 1) r x =
      regradeBigradedKoszulTerm K
        (show (N + 1) + (r + 1) =
            iterationBase r (N + 1) + 1 by
          rw [iterationBase_eq_add]
          omega)
        (bigradedPieceAction K (N + 1) (r + 1) p
          (vertexPowerElement K v hv N) x) := by
  induction N with
  | zero =>
      funext I
      show mulLinear K (coordinateCoefficients v) (r + 1) (x I) = _
      rw [mulLinear_coordinateCoefficients]
      simp only [vertexPowerElement_zero,
        regradeBigradedKoszulTerm_apply,
        bigradedPieceAction_apply]
      exact (regrade_pieceMul_vertexMonomial_left K v hv (x I)).symm
  | succ N ih =>
      rw [iteratedBigradedMulLinear_succ]
      let hdegree :
          (N + 1) + (r + 1) =
            iterationBase r (N + 1) + 1 := by
        rw [iterationBase_eq_add]
        omega
      have ih' :
          iteratedBigradedMulLinear K
              (coordinateCoefficients v) p (N + 1) r x =
            regradeBigradedKoszulTerm K hdegree
              (bigradedPieceAction K (N + 1) (r + 1) p
                (vertexPowerElement K v hv N) x) :=
        ih
      funext I
      simp only [bigradedMulLinear_apply, mulLinear_coordinateCoefficients,
        vertexPowerElement_succ,
        regradeBigradedKoszulTerm_apply,
        bigradedPieceAction_apply]
      rw [congrFun ih' I]
      rw [regradeBigradedKoszulTerm_apply]
      rw [mulVertex_regradePiece K v hdegree]
      rw [bigradedPieceAction_apply]
      rw [← regrade_pieceMul_mulVertex_left K
        (show 0 < N + 1 by omega) v
        (vertexPowerElement K v hv N) (x I)]
      rw [regradePiece_trans]
      congr 1

lemma exists_faceCoordinateFunctional
    {κ : Type*} [Fintype κ]
    (K : PreAbstractSimplicialComplex V)
    (b : κ → V → ℚ)
    (hind : IndependentOnFaces K b)
    (s : Finset V) (hs : s ∈ K.faces) (v : s) :
    ∃ d : Module.Dual ℚ (κ → ℚ),
      ∀ w : s,
        d (fun k => b k w) = if w = v then 1 else 0 := by
  let col : s → (κ → ℚ) := fun w k => b k w
  have hli : LinearIndependent ℚ col := hind s hs
  let S : Set (κ → ℚ) := Set.range col
  have hS : LinearIndepOn ℚ id S := hli.linearIndepOn_id
  have hmem (w : s) :
      col w ∈ hS.extend (Set.subset_univ S) :=
    hS.subset_extend (Set.subset_univ S) ⟨w, rfl⟩
  let B := Module.Basis.extend hS
  let idx (w : s) : hS.extend (Set.subset_univ S) :=
    ⟨col w, hmem w⟩
  refine ⟨B.coord (idx v), ?_⟩
  intro w
  have hBw : B (idx w) = col w :=
    Module.Basis.extend_apply_self hS (idx w)
  change (B.coord (idx v)) (col w) =
    if w = v then 1 else 0
  rw [← hBw, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply]
  have hidx : idx w = idx v ↔ w = v := by
    constructor
    · intro h
      apply hli.injective
      exact congrArg Subtype.val h
    · exact fun h => congrArg idx h
  by_cases hw : w = v
  · simp [hw, hidx]
  · simp [hw, hidx]

/-- Relations generated by a coefficient subfamily are contained in the
relations generated by the full family. -/
lemma linearRelations_le_of_subfamily
    {κ : Type*} [Fintype κ]
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (b : κ → V → ℚ)
    (f : κ → ι) (hf : ∀ j, c (f j) = b j)
    (q : ℕ) :
    linearRelations K b q ≤ linearRelations K c q := by
  rw [linearRelations, linearRelations]
  apply iSup_le
  intro j
  simpa [hf j] using
    (le_iSup
      (fun i : ι => LinearMap.range (mulLinear K (c i) q))
      (f j))

lemma linearRelations_eq_top_of_independentOnFaces
    {κ : Type*} [Fintype κ]
    (K : PreAbstractSimplicialComplex V)
    (b : κ → V → ℚ) (q d : ℕ)
    (hcard : ∀ s ∈ K.faces, s.card ≤ d)
    (hind : IndependentOnFaces K b)
    (hq : d < q + 1) :
    linearRelations K b q = ⊤ := by
  letI mappingConeVertexDecidableEq : DecidableEq V :=
    Classical.decEq V
  let P := fun s : FaceMonomial K (q + 1) =>
    Finsupp.single s 1 ∈ linearRelations K b q
  have hmain :
      ∀ n : ℕ, ∀ s : FaceMonomial K (q + 1),
        d - (monomialSupport s.1).card = n → P s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro s hn
        let S := monomialSupport s.1
        have hsface : S ∈ K.faces :=
          s.2.resolve_left (by omega)
        have hrepeat :
            ∃ v ∈ (s.1 : Multiset V),
              2 ≤ (s.1 : Multiset V).count v := by
          by_contra h
          push Not at h
          have hnodup : (s.1 : Multiset V).Nodup := by
            rw [Multiset.nodup_iff_count_le_one]
            intro v
            by_cases hv : v ∈ (s.1 : Multiset V)
            · exact Nat.lt_succ_iff.mp (h v hv)
            · rw [Multiset.count_eq_zero.mpr hv]
              omega
          have hcardeq :
              S.card = (s.1 : Multiset V).card := by
            have hSto :
                S =
                  @Multiset.toFinset V
                    mappingConeVertexDecidableEq
                    (s.1 : Multiset V) := by
              ext w
              simp [S, monomialSupport]
            rw [hSto]
            exact Multiset.toFinset_card_of_nodup hnodup
          have hsle : S.card ≤ d := hcard S hsface
          have hsdegree :
              (s.1 : Multiset V).card = q + 1 :=
            s.1.property
          omega
        obtain ⟨v, hv, hvcount⟩ := hrepeat
        have hvS : v ∈ S := mem_monomialSupport.mpr hv
        let vs : S := ⟨v, hvS⟩
        obtain ⟨dfun, hdfun⟩ :=
          exists_faceCoordinateFunctional K b hind S hsface vs
        let e : Unit → V → ℚ :=
          fun _ w => dfun (fun k => b k w)
        let L : (κ → ℚ) →ₗ[ℚ] (Unit → ℚ) :=
          {
          toFun z _ := dfun z
          map_add' z w := by
            funext u
            exact map_add dfun z w
          map_smul' a z := by
            funext u
            exact map_smul dfun a z }
        have hcolumn :
            ∀ w, (fun u => e u w) = L (fun k => b k w) := by
          intro w
          funext u
          cases u
          rfl
        have hvSym : v ∈ s.1 := hv
        let p : FaceMonomial K q :=
          eraseFaceMonomial K s v hvSym
        have hpval :
            p.1 = s.1.erase v hvSym := rfl
        have hpsupport : monomialSupport p.1 = S := by
          rw [hpval]
          change monomialSupport (s.1.erase v hvSym) =
            monomialSupport s.1
          ext w
          simp only [mem_monomialSupport]
          constructor
          · exact Multiset.mem_of_mem_erase
          · intro hw
            by_cases hwv : w = v
            · subst w
              have hcons :=
                congrArg
                  (fun z : Sym V (q + 1) =>
                    Multiset.count v (z : Multiset V))
                  (Sym.cons_erase hvSym)
              rw [Sym.coe_cons,
                Multiset.count_cons_self] at hcons
              apply Multiset.count_pos.mp
              have hplus :
                  2 ≤ Multiset.count v
                      ((s.1.erase v hvSym : Sym V q) :
                        Multiset V) + 1 := by
                rw [hcons]
                exact hvcount
              exact Nat.lt_of_succ_le
                (Nat.succ_le_succ_iff.mp hplus)
            · exact (Multiset.mem_erase_of_ne hwv).2 hw
        have hvface :
            insert v (monomialSupport p.1) ∈ K.faces := by
          rw [hpsupport, Finset.insert_eq_of_mem hvS]
          exact hsface
        have hvpivot :
            mulVertex K v q (Finsupp.single p 1) =
              Finsupp.single s 1 := by
          rw [mulVertex_single]
          split
          · congr 1
            apply Subtype.ext
            change v ::ₛ p.1 = s.1
            rw [hpval]
            exact Sym.cons_erase hvSym
          · rename_i h
            exact (h hvface).elim
        have hvcoeff : e () v = 1 := by
          simpa [e, vs] using hdfun vs
        let term : V → Piece K (q + 1) :=
          fun w =>
            e () w • mulVertex K w q (Finsupp.single p 1)
        have htotal :
            (∑ w : V, term w) ∈ linearRelations K b q := by
          have hle :=
            linearRelations_le_of_columnMap K b e L hcolumn q
          have hrel :=
            hle (mulLinear_mem_linearRelations K e q ()
              (Finsupp.single p 1))
          simpa only [mulLinear, LinearMap.sum_apply,
            LinearMap.smul_apply, term] using hrel
        have hresidual :
            (∑ w ∈ (Finset.univ.erase v), term w) ∈
              linearRelations K b q := by
          apply Submodule.sum_mem
          intro w hw
          by_cases hwS : w ∈ S
          · have hwv : w ≠ v := by
              intro hwv
              subst w
              exact (Finset.mem_erase.mp hw).1 rfl
            have hwcoeff : e () w = 0 := by
              have hwvalue := hdfun (⟨w, hwS⟩ : S)
              simpa [e, vs, hwv] using hwvalue
            simp [term, hwcoeff]
          · dsimp only [term]
            apply Submodule.smul_mem
            rw [mulVertex_single]
            split
            · rename_i hwface
              let t : FaceMonomial K (q + 1) :=
                consMonomial w p hwface
              change P t
              apply ih (d - (monomialSupport t.1).card)
              · have htsupport :
                    monomialSupport t.1 = insert w S := by
                  ext u
                  simp [t, monomialSupport_consMonomial,
                    hpsupport]
                have htface :
                    monomialSupport t.1 ∈ K.faces := by
                  rw [htsupport]
                  simpa only [hpsupport] using hwface
                have htcard :
                    (monomialSupport t.1).card = S.card + 1 := by
                  rw [htsupport, Finset.card_insert_of_notMem hwS]
                have htle :
                    (monomialSupport t.1).card ≤ d :=
                  hcard _ htface
                have hScard :
                    S.card =
                      (monomialSupport s.1).card := rfl
                rw [← hn]
                omega
              · rfl
            · exact Submodule.zero_mem _
        rw [← Finset.sum_erase_add Finset.univ term
          (Finset.mem_univ v)] at htotal
        have htarget :=
          Submodule.sub_mem
            (linearRelations K b q) htotal hresidual
        have hvterm : term v = Finsupp.single s 1 := by
          simp [term, hvcoeff, hvpivot]
        simpa [hvterm] using htarget
  rw [Submodule.eq_top_iff']
  intro x
  refine Finsupp.induction_linear x
    (Submodule.zero_mem _) (fun f g hf hg =>
      Submodule.add_mem _ hf hg) ?_
  intro s a
  have hs := hmain (d - (monomialSupport s.1).card) s rfl
  have hscaled :=
    Submodule.smul_mem (linearRelations K b q) a hs
  convert hscaled using 1
  ext t
  by_cases ht : t = s <;> simp [ht]

/-- Removing a coordinate row lowers the exactness threshold by one when
the remaining family contains a homogeneous parameter system. -/
lemma range_bigradedBoundary_eq_ker_of_extend_coordinate
    {κ : Type*} [Fintype κ]
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (b : κ → V → ℚ)
    (f : κ → ι) (hf : ∀ j, c (f j) = b j)
    (d : ℕ) (hd : 0 < d)
    (hcard : ∀ s ∈ K.faces, s.card ≤ d)
    (hind : IndependentOnFaces K b)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces)
    {r p : ℕ}
    (hexact : ∀ s,
      LinearMap.range
          (bigradedKoszulBoundary K
            (extendCoefficients c (coordinateCoefficients v))
            s (p + 2)) =
        LinearMap.ker
          (bigradedKoszulBoundary K
            (extendCoefficients c (coordinateCoefficients v))
            (s + 1) (p + 1))) :
    LinearMap.range
        (bigradedKoszulBoundary K c r (p + 1)) =
      LinearMap.ker
        (bigradedKoszulBoundary K c (r + 1) p) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact bigradedKoszulBoundary_sq K c r p y
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    let z : Piece K (d + 1) :=
      vertexPowerElement K v hv d
    have hzNormalized :
        z ∈ linearRelations K b d := by
      rw [linearRelations_eq_top_of_independentOnFaces
        K b d d hcard hind (by omega)]
      exact Submodule.mem_top
    have hz :
        z ∈ linearRelations K c d :=
      linearRelations_le_of_subfamily K c b f hf d hzNormalized
    have haction :=
      regradedPieceAction_mem_range_of_mem_linearRelations
        K c hd z hz x hx
    have htransport
        {A B Q : ℕ} (hA : Q = A + 1) (hB : Q = B + 1)
        (y : BigradedKoszulTerm (ι := ι) K Q (p + 1))
        (hy :
          regradeBigradedKoszulTerm K hA y ∈
            LinearMap.range
              (bigradedKoszulBoundary K c A (p + 1))) :
        regradeBigradedKoszulTerm K hB y ∈
          LinearMap.range
            (bigradedKoszulBoundary K c B (p + 1)) := by
      have hAB : A = B := by omega
      subst B
      exact hy
    have hiter :
        iteratedBigradedMulLinear K
            (coordinateCoefficients v) (p + 1) (d + 1) r x ∈
          LinearMap.range
            (bigradedKoszulBoundary K c
              (iterationBase r (d + 1)) (p + 1)) := by
      rw [iterated_coordinate_eq_vertexPowerAction K v hv]
      change
        regradeBigradedKoszulTerm K
            (show (d + 1) + (r + 1) =
              iterationBase r (d + 1) + 1 by
              rw [iterationBase_eq_add]
              omega)
            (bigradedPieceAction K (d + 1) (r + 1) (p + 1)
              z x) ∈
          LinearMap.range
            (bigradedKoszulBoundary K c
              (iterationBase r d + 1) (p + 1))
      exact htransport
        (show (d + 1) + (r + 1) =
            (d + (r + 1)) + 1 by omega)
        (show (d + 1) + (r + 1) =
            (iterationBase r d + 1) + 1 by
          rw [iterationBase_eq_add]
          omega)
        _ haction
    exact mem_range_of_iteratedMulLinear_mem_range
      K c (coordinateCoefficients v) hexact x hx (d + 1) hiter

/-- Uniform exactness above a homological threshold. -/
def BigradedExactAbove
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (t : ℕ) : Prop :=
  ∀ r p, t < p + 1 →
    LinearMap.range
        (bigradedKoszulBoundary K c r (p + 1)) =
      LinearMap.ker
        (bigradedKoszulBoundary K c (r + 1) p)

/-- The one-row mapping-cone descent in threshold form. -/
lemma bigradedExactAbove_remove_coordinate
    {κ : Type*} [Fintype κ]
    (K : PreAbstractSimplicialComplex V)
    (c : ι → V → ℚ) (b : κ → V → ℚ)
    (f : κ → ι) (hf : ∀ j, c (f j) = b j)
    (d t : ℕ) (hd : 0 < d)
    (hcard : ∀ s ∈ K.faces, s.card ≤ d)
    (hind : IndependentOnFaces K b)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces)
    (hext :
      BigradedExactAbove K
        (extendCoefficients c (coordinateCoefficients v)) (t + 1)) :
    BigradedExactAbove K c t := by
  intro r p hp
  apply range_bigradedBoundary_eq_ker_of_extend_coordinate
    K c b f hf d hd hcard hind v hv
  intro s
  exact hext s (p + 1) (by omega)

end

end Submission.Helpers.FaceRing
