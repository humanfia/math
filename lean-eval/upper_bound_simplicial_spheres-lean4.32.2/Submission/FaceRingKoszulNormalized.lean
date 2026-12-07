import Submission.FaceRingKoszulMappingCone
import Submission.CoordinateKoszulExact
import Submission.HVector

open BigOperators
open LeanEval.Combinatorics.UpperBoundSimplicialSpheresProblem

namespace Submission.Helpers.FaceRing

noncomputable section

universe u

variable {V ι κ : Type u} [Fintype V] [LinearOrder V]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

local instance normalizedDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance normalizedSumLinearOrder
    {α β : Type*} [Fintype α] [Fintype β] :
    LinearOrder (Sum α β) :=
  Equiv.linearOrder (Fintype.equivFin _)

local instance normalizedOptionLinearOrder
    {α : Type*} [LinearOrder α] :
    LinearOrder (Option α) :=
  mappingConeOptionLinearOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
### Removing the residual coordinate rows

The normalized parameter rows, together with all residual coordinate rows,
are an invertible row change of the full coordinate family.  Reisner
vanishing therefore makes their bigraded Koszul complex exact above the
number of residual vertices.  Removing those coordinate rows one at a time,
using the mapping-cone descent, leaves the normalized family exact in every
positive homological degree.
-/

/-- Reindex a finite family of row coordinates along an equivalence. -/
noncomputable def reindexRowEquiv {α β : Type*}
    (E : α ≃ β) : (α → ℚ) ≃ₗ[ℚ] (β → ℚ) where
  toFun f j := f (E.symm j)
  invFun g i := g (E i)
  left_inv f := by
    funext i
    simp
  right_inv g := by
    funext j
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma reindexRowEquiv_apply {α β : Type*}
    (E : α ≃ β) (f : α → ℚ) (j : β) :
    reindexRowEquiv E f j = f (E.symm j) :=
  rfl

/-- The fixed enumeration of the vertices outside `F`. -/
noncomputable def residualVertexEquivFin (F : Finset V) :
    ResidualVertex F ≃ Fin (Fintype.card (ResidualVertex F)) :=
  Fintype.equivFin _

/-- The first `r` residual vertices in the fixed enumeration. -/
noncomputable def residualVertexAt (F : Finset V)
    (r : ℕ) (hr : r < Fintype.card (ResidualVertex F)) :
    ResidualVertex F :=
  (residualVertexEquivFin F).symm ⟨r, hr⟩

/-- The normalized rows followed by the first `r` residual coordinate rows. -/
noncomputable def partialNormalizedCoefficients
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (r : ℕ) (hr : r ≤ Fintype.card (ResidualVertex F)) :
    Sum F (Fin r) → V → ℚ
  | Sum.inl i => normalizedCoefficients F a i
  | Sum.inr j =>
      coordinateCoefficients
        (((residualVertexEquivFin F).symm
          ⟨j, lt_of_lt_of_le j.isLt hr⟩ : ResidualVertex F) : V)

@[simp]
lemma partialNormalizedCoefficients_inl
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (r : ℕ) (hr : r ≤ Fintype.card (ResidualVertex F))
    (i : F) :
    partialNormalizedCoefficients F a r hr (Sum.inl i) =
      normalizedCoefficients F a i :=
  rfl

@[simp]
lemma partialNormalizedCoefficients_inr
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (r : ℕ) (hr : r ≤ Fintype.card (ResidualVertex F))
    (j : Fin r) :
    partialNormalizedCoefficients F a r hr (Sum.inr j) =
      coordinateCoefficients
        (((residualVertexEquivFin F).symm
          ⟨j, lt_of_lt_of_le j.isLt hr⟩ : ResidualVertex F) : V) :=
  rfl

@[simp]
lemma partialNormalizedCoefficients_full_inr
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (j : Fin (Fintype.card (ResidualVertex F))) :
    partialNormalizedCoefficients F a
        (Fintype.card (ResidualVertex F)) le_rfl (Sum.inr j) =
      coordinateCoefficients
        (((residualVertexEquivFin F).symm j :
          ResidualVertex F) : V) := by
  congr 2

/-- Inserting a last residual row identifies the new index with an
`Option`-extension of the preceding index. -/
def partialStepIndexEquiv (α : Type*) (r : ℕ) :
    Option (Sum α (Fin r)) ≃ Sum α (Fin (r + 1)) :=
  (Equiv.optionEquivSumPUnit.{0} (Sum α (Fin r))).trans
    ((Equiv.sumAssoc α (Fin r) PUnit.{1}).trans
      ((Equiv.sumCongr (Equiv.refl α)
          (Equiv.optionEquivSumPUnit.{0} (Fin r)).symm).trans
        (Equiv.sumCongr (Equiv.refl α)
          finSuccEquivLast.symm)))

@[simp]
lemma partialStepIndexEquiv_none (α : Type*) (r : ℕ) :
    partialStepIndexEquiv α r none =
      Sum.inr (Fin.last r) := by
  simp [partialStepIndexEquiv]

@[simp]
lemma partialStepIndexEquiv_some_inl
    (α : Type*) (r : ℕ) (i : α) :
    partialStepIndexEquiv α r (some (Sum.inl i)) =
      Sum.inl i := by
  simp [partialStepIndexEquiv]

@[simp]
lemma partialStepIndexEquiv_some_inr
    (α : Type*) (r : ℕ) (j : Fin r) :
    partialStepIndexEquiv α r (some (Sum.inr j)) =
      Sum.inr (Fin.castSucc j) := by
  simp [partialStepIndexEquiv]

/-- The last residual row in the `(r+1)`-row partial family is the next
coordinate form, and all earlier rows agree with the `r`-row family. -/
lemma partialNormalizedCoefficients_step_column
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (r : ℕ) (hr : r < Fintype.card (ResidualVertex F))
    (v : V) :
    (fun j =>
        extendCoefficients
          (partialNormalizedCoefficients F a r (Nat.le_of_lt hr))
          (coordinateCoefficients
            ((residualVertexAt F r hr : ResidualVertex F) : V)) j v) =
      reindexRowEquiv (partialStepIndexEquiv F r).symm
        (fun j =>
          partialNormalizedCoefficients F a (r + 1) (by omega) j v) := by
  funext j
  cases j with
  | none =>
      simp only [extendCoefficients, reindexRowEquiv_apply,
        Equiv.symm_symm, partialStepIndexEquiv_none]
      rw [partialNormalizedCoefficients_inr]
      congr 2
  | some j =>
      cases j with
      | inl i =>
          simp [extendCoefficients, reindexRowEquiv_apply]
      | inr j =>
          simp only [extendCoefficients, reindexRowEquiv_apply,
            Equiv.symm_symm, partialStepIndexEquiv_some_inr]
          rw [partialNormalizedCoefficients_inr,
            partialNormalizedCoefficients_inr]
          congr 2

/-- Exactness is unchanged when the `(r+1)`-row partial family is viewed as
the `Option`-extension of the `r`-row family. -/
lemma bigradedExactAbove_extend_partialNormalizedCoefficients
    (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (r : ℕ) (hr : r < Fintype.card (ResidualVertex F))
    (t : ℕ)
    (hpartial :
      BigradedExactAbove K
        (partialNormalizedCoefficients F a (r + 1) (by omega)) t) :
    BigradedExactAbove K
      (extendCoefficients
        (partialNormalizedCoefficients F a r (Nat.le_of_lt hr))
        (coordinateCoefficients
          ((residualVertexAt F r hr : ResidualVertex F) : V))) t := by
  intro s p hp
  apply range_bigradedKoszulBoundary_eq_ker_rowChange
    K
    (partialNormalizedCoefficients F a (r + 1) (by omega))
    (extendCoefficients
      (partialNormalizedCoefficients F a r (Nat.le_of_lt hr))
      (coordinateCoefficients
        ((residualVertexAt F r hr : ResidualVertex F) : V)))
    (reindexRowEquiv (partialStepIndexEquiv F r).symm)
    (partialNormalizedCoefficients_step_column F a r hr)
  exact hpartial s p hp

/-- A triangular shear which replaces the pivot coordinate rows by the
normalized parameter rows and leaves all residual coordinate rows fixed. -/
noncomputable def normalizedShearEquiv
    (F : Finset V) (a : F → ResidualVertex F → ℚ) :
    (Sum F (ResidualVertex F) → ℚ) ≃ₗ[ℚ]
      (Sum F (ResidualVertex F) → ℚ) where
  toFun f
    | Sum.inl i =>
        f (Sum.inl i) +
          ∑ v : ResidualVertex F, a i v * f (Sum.inr v)
    | Sum.inr v => f (Sum.inr v)
  invFun g
    | Sum.inl i =>
        g (Sum.inl i) -
          ∑ v : ResidualVertex F, a i v * g (Sum.inr v)
    | Sum.inr v => g (Sum.inr v)
  left_inv f := by
    funext j
    cases j with
    | inl i =>
        simp
    | inr v =>
        rfl
  right_inv g := by
    funext j
    cases j with
    | inl i =>
        simp
    | inr v =>
        rfl
  map_add' f g := by
    funext j
    cases j with
    | inl i =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
    | inr v =>
        rfl
  map_smul' b f := by
    funext j
    cases j with
    | inl i =>
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro x _hx
        ring
    | inr v =>
        rfl

@[simp]
lemma normalizedShearEquiv_inl
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (f : Sum F (ResidualVertex F) → ℚ) (i : F) :
    normalizedShearEquiv F a f (Sum.inl i) =
      f (Sum.inl i) +
        ∑ v : ResidualVertex F, a i v * f (Sum.inr v) :=
  rfl

@[simp]
lemma normalizedShearEquiv_inr
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (f : Sum F (ResidualVertex F) → ℚ)
    (v : ResidualVertex F) :
    normalizedShearEquiv F a f (Sum.inr v) =
      f (Sum.inr v) :=
  rfl

/-- A residually indexed Kronecker sum selects its coefficient exactly when
the ambient vertex is residual. -/
lemma sum_residual_mul_coordinateCoefficients
    (F : Finset V) (a : ResidualVertex F → ℚ) (v : V) :
    (∑ w : ResidualVertex F,
        a w * coordinateCoefficients (w : V) v) =
      if hv : v ∉ F then a ⟨v, hv⟩ else 0 := by
  by_cases hv : v ∈ F
  · rw [dif_neg (not_not.mpr hv)]
    apply Finset.sum_eq_zero
    intro w _hw
    have hwv : (w : V) ≠ v := by
      intro h
      exact w.property (h.symm ▸ hv)
    simp [coordinateCoefficients, hwv]
  · rw [dif_pos hv]
    let w₀ : ResidualVertex F := ⟨v, hv⟩
    rw [Finset.sum_eq_single w₀]
    · simp [coordinateCoefficients, w₀]
    · intro w _hw hne
      have hwv : (w : V) ≠ v := by
        intro h
        exact hne (Subtype.ext h)
      simp [coordinateCoefficients, hwv]
    · simp

/-- The full normalized-plus-residual family is an invertible row change of
the full coordinate family. -/
noncomputable def normalizedCoordinateRowEquiv
    (F : Finset V) (a : F → ResidualVertex F → ℚ) :
    (V → ℚ) ≃ₗ[ℚ]
      (Sum F (Fin (Fintype.card (ResidualVertex F))) → ℚ) :=
  reindexRowEquiv
      (Equiv.sumCompl (fun v : V => v ∈ F)).symm ≪≫ₗ
    normalizedShearEquiv F a ≪≫ₗ
      reindexRowEquiv
        (Equiv.sumCongr (Equiv.refl F) (residualVertexEquivFin F))

lemma normalizedCoordinateRowEquiv_column
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (v : V) :
    (fun j =>
        partialNormalizedCoefficients F a
          (Fintype.card (ResidualVertex F)) le_rfl j v) =
      normalizedCoordinateRowEquiv F a
        (fun w => coordinateCoefficients w v) := by
  funext j
  cases j with
  | inl i =>
      change
        normalizedCoefficients F a i v =
          coordinateCoefficients (i : V) v +
            ∑ w : ResidualVertex F,
              a i w * coordinateCoefficients (w : V) v
      rw [sum_residual_mul_coordinateCoefficients]
      by_cases hvF : v ∈ F
      · have hres : ¬v ∉ F := not_not.mpr hvF
        by_cases hvi : v = (i : V)
        · subst v
          simp [normalizedCoefficients, coordinateCoefficients, i.property]
        · have hiv : (i : V) ≠ v := Ne.symm hvi
          simp [normalizedCoefficients, coordinateCoefficients,
            hvF, hres, hvi, hiv]
      · have hvi : v ≠ (i : V) := by
          intro h
          exact hvF (h.symm ▸ i.property)
        have hiv : (i : V) ≠ v := Ne.symm hvi
        simp [normalizedCoefficients, coordinateCoefficients,
          hvF, hvi, hiv]
  | inr j =>
      rw [partialNormalizedCoefficients_full_inr]
      rfl

/-- Reisner exactness for coordinates transfers to the full
normalized-plus-residual row family. -/
lemma bigradedExactAbove_partialNormalizedCoefficients_full
    (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (hK :
      DehnSommerville.FinitePolyhedron.HasReisnerVanishing K F.card) :
    BigradedExactAbove K
      (partialNormalizedCoefficients F a
        (Fintype.card (ResidualVertex F)) le_rfl)
      (Fintype.card (ResidualVertex F)) := by
  intro r p hp
  apply range_bigradedKoszulBoundary_eq_ker_rowChange
    K coordinateCoefficients
    (partialNormalizedCoefficients F a
      (Fintype.card (ResidualVertex F)) le_rfl)
    (normalizedCoordinateRowEquiv F a)
    (normalizedCoordinateRowEquiv_column F a)
  apply range_coordinateBigradedBoundary_eq_ker_of_reisner
    K F.card hK
  simpa [card_residualVertex] using hp

/-- One residual coordinate can be removed from a partial normalized family,
lowering the exactness threshold by one. -/
lemma bigradedExactAbove_partialNormalizedCoefficients_pred
    (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (hFpos : 0 < F.card)
    (hcard : ∀ s ∈ K.faces, s.card ≤ F.card)
    (hind : IndependentOnFaces K (normalizedCoefficients F a))
    (hvertex : ∀ v : V, ({v} : Finset V) ∈ K.faces)
    (r : ℕ) (hr : r < Fintype.card (ResidualVertex F))
    (hpartial :
      BigradedExactAbove K
        (partialNormalizedCoefficients F a (r + 1) (by omega))
        (r + 1)) :
    BigradedExactAbove K
      (partialNormalizedCoefficients F a r (Nat.le_of_lt hr)) r := by
  apply bigradedExactAbove_remove_coordinate
    K
    (partialNormalizedCoefficients F a r (Nat.le_of_lt hr))
    (normalizedCoefficients F a)
    Sum.inl
    (fun i => rfl)
    F.card r hFpos hcard hind
    (residualVertexAt F r hr)
    (hvertex (residualVertexAt F r hr))
  exact bigradedExactAbove_extend_partialNormalizedCoefficients
    K F a r hr (r + 1) hpartial

/-- Iterating the one-row descent removes every residual coordinate row. -/
lemma bigradedExactAbove_partialNormalizedCoefficients
    (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (hK :
      DehnSommerville.FinitePolyhedron.HasReisnerVanishing K F.card)
    (hFpos : 0 < F.card)
    (hcard : ∀ s ∈ K.faces, s.card ≤ F.card)
    (hind : IndependentOnFaces K (normalizedCoefficients F a))
    (hvertex : ∀ v : V, ({v} : Finset V) ∈ K.faces)
    (r : ℕ) (hr : r ≤ Fintype.card (ResidualVertex F)) :
    BigradedExactAbove K
      (partialNormalizedCoefficients F a r hr) r := by
  let m := Fintype.card (ResidualVertex F)
  have hfull :
      BigradedExactAbove K
        (partialNormalizedCoefficients F a m le_rfl) m := by
    exact bigradedExactAbove_partialNormalizedCoefficients_full K F a hK
  have hdescend :
      ∀ gap r (hrm : r ≤ m), m = r + gap →
        BigradedExactAbove K
          (partialNormalizedCoefficients F a r hrm) r := by
    intro gap
    induction gap with
    | zero =>
        intro r hrm hm
        have hrmEq : r = m := by omega
        subst r
        simpa using hfull
    | succ gap ih =>
        intro r hrm hm
        have hrlt : r < m := by omega
        have hrsm : r + 1 ≤ m := by omega
        have hm' : m = (r + 1) + gap := by omega
        have hsucc :
            BigradedExactAbove K
              (partialNormalizedCoefficients F a (r + 1) hrsm)
              (r + 1) :=
          ih (r + 1) hrsm hm'
        exact bigradedExactAbove_partialNormalizedCoefficients_pred
          K F a hFpos hcard hind hvertex r hrlt (by
            simpa using hsucc)
  exact hdescend (m - r) r hr (by omega)

/-- With no residual rows left, the partial family is just the normalized
family, up to the unique empty-summand reindexing. -/
lemma bigradedExactAbove_normalizedCoefficients
    (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (hK :
      DehnSommerville.FinitePolyhedron.HasReisnerVanishing K F.card)
    (hFpos : 0 < F.card)
    (hcard : ∀ s ∈ K.faces, s.card ≤ F.card)
    (hind : IndependentOnFaces K (normalizedCoefficients F a))
    (hvertex : ∀ v : V, ({v} : Finset V) ∈ K.faces) :
    BigradedExactAbove K (normalizedCoefficients F a) 0 := by
  have hpartial :=
    bigradedExactAbove_partialNormalizedCoefficients
      K F a hK hFpos hcard hind hvertex 0 (Nat.zero_le _)
  intro r p hp
  apply range_bigradedKoszulBoundary_eq_ker_rowChange
    K
    (partialNormalizedCoefficients F a 0 (Nat.zero_le _))
    (normalizedCoefficients F a)
    (reindexRowEquiv (Equiv.sumEmpty F (Fin 0)))
    (fun v => by
      funext i
      rfl)
  exact hpartial r p hp

/-!
### Returning to the fixed-total-degree complex

The bigraded and degreewise presentations differ only by the bookkeeping
identity `q - (p + 1) + 1 = q - p`; in exterior degree zero there is also
the canonical evaluation at the empty wedge.
-/

private noncomputable def degreewisePieceCastLinearEquiv
    (K : PreAbstractSimplicialComplex V) {a b : ℕ} (h : a = b) :
    Piece K a ≃ₗ[ℚ] Piece K b :=
  LinearEquiv.cast (R := ℚ) (M := fun n => Piece K n) h

private lemma degreewisePieceCast_mulLinear
    (K : PreAbstractSimplicialComplex V) (c : V → ℚ)
    {A B R : ℕ} (hA : A = R) (hAB : A + 1 = B)
    (hB : B = R + 1) (y : Piece K A) :
    mulLinear K c R (degreewisePieceCastLinearEquiv K hA y) =
      degreewisePieceCastLinearEquiv K hB
        (degreewisePieceCastLinearEquiv K hAB
          (mulLinear K c A y)) := by
  subst R
  subst B
  rfl

private noncomputable def degreewiseBigradedEquivZero
    (K : PreAbstractSimplicialComplex V)
    (q r : ℕ) (hr : q - 0 = r) :
    DegreewiseKoszulTerm (ι := ι) K q 0 ≃ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K r 0 := by
  have hqr : q = r := by omega
  exact (koszulTermZeroEquiv (ι := ι) K q).symm.trans
    (LinearEquiv.piCongrRight fun _ =>
      degreewisePieceCastLinearEquiv K hqr)

private noncomputable def degreewiseBigradedEquivSucc
    (K : PreAbstractSimplicialComplex V)
    (q p r : ℕ) (hr : q - (p + 1) = r) :
    DegreewiseKoszulTerm (ι := ι) K q (p + 1) ≃ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K r (p + 1) :=
  LinearEquiv.piCongrRight fun _ =>
    degreewisePieceCastLinearEquiv K hr

/-- Identify a degreewise term with a bigraded term of the same polynomial
degree.  The equality argument records that degree explicitly. -/
noncomputable def degreewiseBigradedEquiv
    (K : PreAbstractSimplicialComplex V)
    (q : ℕ) :
    (p r : ℕ) → (hr : q - p = r) →
      DegreewiseKoszulTerm (ι := ι) K q p ≃ₗ[ℚ]
        BigradedKoszulTerm (ι := ι) K r p
  | 0, r, hr => degreewiseBigradedEquivZero K q r hr
  | p + 1, r, hr => degreewiseBigradedEquivSucc K q p r hr

@[simp]
private lemma degreewiseBigradedEquiv_zero
    (K : PreAbstractSimplicialComplex V)
    (q r : ℕ) (hr : q - 0 = r) :
    degreewiseBigradedEquiv (ι := ι) K q 0 r hr =
      degreewiseBigradedEquivZero K q r hr := by
  rfl

@[simp]
private lemma degreewiseBigradedEquiv_succ
    (K : PreAbstractSimplicialComplex V)
    (q p r : ℕ) (hr : q - (p + 1) = r) :
    degreewiseBigradedEquiv (ι := ι) K q (p + 1) r hr =
      degreewiseBigradedEquivSucc K q p r hr := by
  rfl

/-- The term identification intertwines the two versions of the Koszul
differential. -/
lemma degreewiseBigradedEquiv_boundary
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q p r : ℕ) (hpq : p + 1 ≤ q)
    (hr : q - (p + 1) = r)
    (hr' : q - p = r + 1)
    (x : DegreewiseKoszulTerm (ι := ι) K q (p + 1)) :
    degreewiseBigradedEquiv K q p (r + 1) hr'
        (degreewiseKoszulBoundary K c q p hpq x) =
      bigradedKoszulBoundary K c r p
        (degreewiseBigradedEquiv K q (p + 1) r hr x) := by
  cases p with
  | zero =>
      have hq : q = r + 1 := by omega
      subst q
      funext J
      rw [wedgeIndex_zero_eq J]
      simp [degreewiseBigradedEquiv_zero,
        degreewiseBigradedEquiv_succ,
        degreewiseBigradedEquivZero,
        degreewiseBigradedEquivSucc,
        degreewisePieceCastLinearEquiv, LinearEquiv.trans_apply,
        LinearEquiv.piCongrRight_apply,
        degreewiseKoszulBoundary, koszulBoundaryZero,
        koszulTermZeroEquiv, koszulBoundary,
        bigradedKoszulBoundary, zeroWedgeIndex,
        insertWedgeSign, insertWedgeIndex, singletonWedgeIndex]
      apply Finset.sum_congr rfl
      intro i _hi
      convert rfl using 1
      simp [zeroWedgeIndex, insertWedgeIndex, insertWedgeSign,
        singletonWedgeIndex]
      cases r <;> rfl
  | succ p =>
      have hq : q = r + (p + 2) := by omega
      subst q
      have hsource : r + (p + 2) - (p + 1 + 1) = r := by omega
      have htarget : r + (p + 2) - (p + 1) = r + 1 := by omega
      funext J
      simp [degreewiseKoszulBoundary,
        degreewiseBigradedEquiv_succ,
        degreewiseBigradedEquivSucc,
        LinearEquiv.piCongrRight_apply,
        degreewisePieceCastLinearEquiv, bigradedKoszulBoundary,
        koszulBoundary, hsource, htarget]
      apply Finset.sum_congr rfl
      intro i _hi
      convert rfl using 1
      by_cases hi : i ∈ (J : Finset ι)
      · rw [dif_pos hi, dif_pos hi]
        exact (map_zero (degreewisePieceCastLinearEquiv K hr')).symm
      · rw [dif_neg hi, dif_neg hi]
        change insertWedgeSign J i • _ =
          degreewisePieceCastLinearEquiv K hr'
            (insertWedgeSign J i • _)
        rw [map_smul]
        congr 1
        set y := x (insertWedgeIndex J i hi) with hy
        clear_value y
        clear hy x
        rw [pieceCastLinearMap_apply]
        change mulLinear K (c i) r
            (degreewisePieceCastLinearEquiv K hr y) =
          degreewisePieceCastLinearEquiv K hr'
            (degreewisePieceCastLinearEquiv K (by omega)
              (mulLinear K (c i)
                (r + (p + 2) - (p + 1 + 1)) y))
        exact degreewisePieceCast_mulLinear K (c i) hr (by omega) hr' y

/-- Exact bigraded segments give exact consecutive maps in every positive
fixed total degree. -/
lemma range_degreewiseKoszulBoundary_eq_ker_of_bigradedExactAbove
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (hbig : BigradedExactAbove K c 0)
    (q p : ℕ) (hpq : p + 2 ≤ q) :
    LinearMap.range
        (degreewiseKoszulBoundary K c q (p + 1) (by omega)) =
      LinearMap.ker
        (degreewiseKoszulBoundary K c q p (by omega)) := by
  let r := q - (p + 2)
  have hr₀ : q - (p + 2) = r := rfl
  have hr₁ : q - (p + 1) = r + 1 := by
    dsimp [r]
    omega
  have hr₂ : q - p = r + 2 := by
    dsimp [r]
    omega
  let E₀ :
      DegreewiseKoszulTerm (ι := ι) K q (p + 2) ≃ₗ[ℚ]
        BigradedKoszulTerm (ι := ι) K r (p + 2) :=
    degreewiseBigradedEquiv K q (p + 2) r hr₀
  let E₁ :
      DegreewiseKoszulTerm (ι := ι) K q (p + 1) ≃ₗ[ℚ]
        BigradedKoszulTerm (ι := ι) K (r + 1) (p + 1) :=
    degreewiseBigradedEquiv K q (p + 1) (r + 1) hr₁
  let E₂ :
      DegreewiseKoszulTerm (ι := ι) K q p ≃ₗ[ℚ]
        BigradedKoszulTerm (ι := ι) K (r + 2) p :=
    degreewiseBigradedEquiv K q p (r + 2) hr₂
  have hnext :
      ∀ x : DegreewiseKoszulTerm (ι := ι) K q (p + 2),
        E₁ (degreewiseKoszulBoundary K c q (p + 1) (by omega) x) =
          bigradedKoszulBoundary K c r (p + 1) (E₀ x) := by
    intro x
    exact degreewiseBigradedEquiv_boundary
      K c q (p + 1) r (by omega) hr₀ hr₁ x
  have hcurrent :
      ∀ x : DegreewiseKoszulTerm (ι := ι) K q (p + 1),
        E₂ (degreewiseKoszulBoundary K c q p (by omega) x) =
          bigradedKoszulBoundary K c (r + 1) p (E₁ x) := by
    intro x
    exact degreewiseBigradedEquiv_boundary
      K c q p (r + 1) (by omega) hr₁ hr₂ x
  have hexact :
      LinearMap.range
          (bigradedKoszulBoundary K c r (p + 1)) =
        LinearMap.ker
          (bigradedKoszulBoundary K c (r + 1) p) :=
    hbig r p (by omega)
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    apply E₂.injective
    rw [map_zero, hcurrent, hnext]
    exact bigradedKoszulBoundary_sq K c r p (E₀ y)
  · intro x hx
    have hcycle :
        E₁ x ∈
          LinearMap.ker
            (bigradedKoszulBoundary K c (r + 1) p) := by
      rw [LinearMap.mem_ker]
      rw [← hcurrent, LinearMap.mem_ker.mp hx, map_zero]
    rw [← hexact] at hcycle
    obtain ⟨y, hy⟩ := hcycle
    refine ⟨E₀.symm y, ?_⟩
    apply E₁.injective
    rw [hnext]
    simpa using hy

/-- Bigraded exactness in positive homological degrees, together with the
normalized top-map argument, gives the exactness package used by the
`h`-vector calculation. -/
lemma normalizedKoszulExactInDegree_of_bigradedExactAbove
    (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (hbig :
      BigradedExactAbove K (normalizedCoefficients F a) 0)
    (hvertex : ∀ r : F, ({(r : V)} : Finset V) ∈ K.faces)
    (q : ℕ) (hq : 0 < q) :
    KoszulExactInDegree K (normalizedCoefficients F a) q hq := by
  constructor
  · intro p hp
    exact range_degreewiseKoszulBoundary_eq_ker_of_bigradedExactAbove
      K (normalizedCoefficients F a) hbig q p hp
  · exact degreewiseKoszulBoundary_top_injective_normalized
      K F a hvertex q hq

end

end Submission.Helpers.FaceRing

namespace Submission.Helpers.HVector

noncomputable section

open DehnSommerville
open DehnSommerville.FinitePolyhedron

/-- Every vertex of the finite vertex model is an active singleton face. -/
lemma vertexComplex_singleton_mem {d : ℕ}
    (X : FiniteSimplicialSphere d) (v : Vertex X) :
    ({v} : Finset (Vertex X)) ∈ (vertexComplex X).faces := by
  rw [mem_vertexComplex_faces]
  have hvvertices : v.1 ∈ X.K.vertices := v.2
  rw [Geometry.SimplicialComplex.vertices_eq] at hvvertices
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hvvertices
  obtain ⟨hsface, hvs⟩ := Set.mem_iUnion.mp hs
  have hsingleton : ({v.1} : Finset _) ∈ X.K.faces :=
    X.K.down_closed hsface (Finset.singleton_subset_iff.mpr hvs)
      (Finset.singleton_nonempty _)
  simpa [vertexEmbedding] using hsingleton

/-- Reisner vanishing and the normalized mapping-cone descent supply all
first-half `h`-vector bounds. -/
lemma hVector_le_multichoose_firstHalf_of_reisnerKoszul
    {d n : ℕ} (X : FiniteSimplicialSphere d)
    (hn : faceCount X 0 = n) (hdn : d ≤ n) (hd : 0 < d) :
    ∀ j, 2 * j ≤ d →
      hVector X j ≤ ((n - d).multichoose j : ℤ) := by
  obtain ⟨F, hF⟩ := exists_pivotSet_card_dim X hn hdn
  let a : F → FaceRing.ResidualVertex F → ℚ :=
    FaceRing.genericResidualCoefficients F
  have hcard :
      ∀ s ∈ (vertexComplex X).faces, s.card ≤ F.card := by
    intro s hs
    rw [hF]
    exact vertexComplex_face_card_le_dim X s hs
  have hind :
      FaceRing.IndependentOnFaces (vertexComplex X)
        (FaceRing.normalizedCoefficients F a) := by
    dsimp [a]
    exact FaceRing.normalized_genericResidual_independentOnFaces
      (vertexComplex X) F hcard
  have hreisner :
      HasReisnerVanishing (vertexComplex X) F.card := by
    simpa [hF] using vertexComplex_hasReisnerVanishing X
  have hbig :
      FaceRing.BigradedExactAbove (vertexComplex X)
        (FaceRing.normalizedCoefficients F a) 0 :=
    FaceRing.bigradedExactAbove_normalizedCoefficients
      (vertexComplex X) F a hreisner (by omega) hcard hind
      (vertexComplex_singleton_mem X)
  apply hVector_le_multichoose_firstHalf_of_normalizedKoszulExact
    X hn F hF a
  intro j hj _hjhalf
  exact FaceRing.normalizedKoszulExactInDegree_of_bigradedExactAbove
    (vertexComplex X) F a hbig
    (fun r => vertexComplex_singleton_mem X r) j hj

/-- The complete face-number bound obtained from the normalized Koszul
exactness argument. -/
lemma faceCount_le_cyclicPolytopeFaceCount_of_reisnerKoszul
    {d n k : ℕ} (X : FiniteSimplicialSphere d)
    (hn : faceCount X 0 = n) (hdn : d < n)
    (hk : k < d) (hd : 0 < d) :
    faceCount X k ≤ cyclicPolytopeFaceCount n d k := by
  exact faceCount_le_cyclicPolytopeFaceCount_of_hVector_firstHalf
    X hdn hk
    (hVector_le_multichoose_firstHalf_of_reisnerKoszul
      X hn hdn.le hd)

end

end Submission.Helpers.HVector
