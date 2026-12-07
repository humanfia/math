import Submission.ExteriorPfaffian

open scoped BigOperators

namespace Submission.PfaffianDet

open ExteriorAlgebra
open Submission.ExteriorPfaffian

variable {α : Type*} [Fintype α] [LinearOrder α]

omit [LinearOrder α] in
theorem sum_four_rotate {M : Type*} [AddCommMonoid M]
    (f : α → α → α → α → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) =
      ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) =
        ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]

noncomputable abbrev coordinateMatrixMap (P : Matrix α α ℝ) :
    Coordinate α →ₗ[ℝ] Coordinate α := P.mulVecLin

theorem coordinateMatrixMap_basis (P : Matrix α α ℝ) (i : α) :
    coordinateMatrixMap P (coordinateBasis i) = P.col i := by
  classical
  simp [coordinateMatrixMap, coordinateBasis]

theorem exteriorMap_coordinateMatrixMap_edgeWedge
    (P : Matrix α α ℝ) (i j : α) :
    ExteriorAlgebra.map (coordinateMatrixMap P) (edgeWedge i j) =
      ∑ k : α, ∑ l : α,
        (P k i * P l j) • edgeWedge k l := by
  classical
  rw [edgeWedge, map_mul, ExteriorAlgebra.map_apply_ι,
    ExteriorAlgebra.map_apply_ι, coordinateMatrixMap_basis,
    coordinateMatrixMap_basis]
  have hcol (q : α) : P.col q =
      ∑ k : α, P k q • coordinateBasis k := by
    simpa [coordinateBasis] using
      (coordinateBasis.sum_repr (P.col q)).symm
  rw [hcol i, hcol j]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [smul_smul]
  simp [edgeWedge, mul_comm]

theorem exteriorMap_coordinateMatrixMap_skewTwoForm
    (P A : Matrix α α ℝ) :
    ExteriorAlgebra.map (coordinateMatrixMap P) (skewTwoForm A) =
      skewTwoForm (P * A * P.transpose) := by
  classical
  rw [skewTwoForm, skewTwoForm, map_smul]
  simp_rw [map_sum, map_smul,
    exteriorMap_coordinateMatrixMap_edgeWedge]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.smul_sum, smul_smul]
  -- Both sides are the same finite fourfold sum, with only the order of
  -- summation and scalar multiplication changed.
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
  change
    (∑ i, ∑ j, ∑ k, ∑ l,
      (1 / 2 * (A i j * (P k i * P l j))) • edgeWedge k l) =
    ∑ k, ∑ l, ∑ j, ∑ i,
      (1 / 2 * (P k i * A i j * P l j)) • edgeWedge k l
  calc
    (∑ i, ∑ j, ∑ k, ∑ l,
        (1 / 2 * (A i j * (P k i * P l j))) • edgeWedge k l) =
      ∑ k, ∑ l, ∑ i, ∑ j,
        (1 / 2 * (A i j * (P k i * P l j))) • edgeWedge k l :=
      sum_four_rotate _
    _ = ∑ k, ∑ l, ∑ j, ∑ i,
        (1 / 2 * (P k i * A i j * P l j)) • edgeWedge k l := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring

theorem coe_exteriorPower_map_coordinateMatrixMap
    (m : ℕ) (P : Matrix α α ℝ) (x : ⋀[ℝ]^m (Coordinate α)) :
    ((exteriorPower.map m (coordinateMatrixMap P) x :
        ⋀[ℝ]^m (Coordinate α)) : ExteriorAlgebra ℝ (Coordinate α)) =
      ExteriorAlgebra.map (coordinateMatrixMap P)
        (x : ExteriorAlgebra ℝ (Coordinate α)) := by
  let inclusion : (⋀[ℝ]^m (Coordinate α)) →ₗ[ℝ]
      ExteriorAlgebra ℝ (Coordinate α) := Submodule.subtype _
  have hmaps : inclusion.comp
        (exteriorPower.map m (coordinateMatrixMap P)) =
      (ExteriorAlgebra.map (coordinateMatrixMap P)).toLinearMap.comp
        inclusion := by
    apply (coordinateBasis.exteriorPower m).ext
    intro s
    rw [exteriorPower.basis_apply]
    simp only [LinearMap.comp_apply, inclusion, Submodule.coe_subtype]
    rw [exteriorPower.map_apply_ιMulti_family,
      exteriorPower.ιMulti_family_apply_coe,
      exteriorPower.ιMulti_family_apply_coe]
    change ExteriorAlgebra.ιMulti ℝ m
        ((coordinateMatrixMap P ∘ coordinateBasis) ∘
          Set.powersetCard.ofFinEmbEquiv.symm s) =
      ExteriorAlgebra.map (coordinateMatrixMap P)
        (ExteriorAlgebra.ιMulti ℝ m
          (coordinateBasis ∘ Set.powersetCard.ofFinEmbEquiv.symm s))
    rw [ExteriorAlgebra.map_apply_ιMulti]
    rfl
  exact LinearMap.congr_fun hmaps x

theorem topExteriorCoefficient_map_coordinateMatrixMap
    (P : Matrix α α ℝ)
    (x : ⋀[ℝ]^(Fintype.card α) (Coordinate α)) :
    topExteriorCoefficient
        (exteriorPower.map (Fintype.card α) (coordinateMatrixMap P) x) =
      P.det * topExteriorCoefficient x := by
  let b := (coordinateBasis (α := α)).exteriorPower (Fintype.card α)
  have hsTop (s : Set.powersetCard α (Fintype.card α)) :
      s = topPowerset (α := α) := by
    apply Subtype.ext
    exact s.val.card_eq_iff_eq_univ.mp (by simp)
  have hmaps : topExteriorCoefficient.comp
        (exteriorPower.map (Fintype.card α) (coordinateMatrixMap P)) =
      P.det • topExteriorCoefficient := by
    apply b.ext
    intro s
    have hs := hsTop s
    subst s
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    rw [exteriorPower.basis_apply,
      exteriorPower.map_apply_ιMulti_family]
    simp only [exteriorPower.ιMulti_family]
    rw [topExteriorCoefficient_ιMulti]
    have hmatrix :
        Matrix.of (fun i j =>
          ((coordinateMatrixMap P ∘ coordinateBasis) ∘
            Set.powersetCard.ofFinEmbEquiv.symm
              (topPowerset (α := α))) i
            (topIndex j)) =
          (Matrix.reindex (topIndexEquiv (α := α)).symm
            (topIndexEquiv (α := α)).symm P).transpose := by
      ext i j
      simp [topIndex, topIndexEquiv]
    rw [hmatrix, Matrix.det_transpose, Matrix.det_reindex_self]
    simp [topExteriorCoefficient]
    change P.det = P.det *
      (Matrix.of fun i j =>
        (Pi.single (topIndex i) (1 : ℝ) : α → ℝ) (topIndex j)).det
    have hone :
        Matrix.of (fun i j =>
          (Pi.single (topIndex i) (1 : ℝ) : α → ℝ) (topIndex j)) =
          (1 : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · have hindex : topIndex i ≠ topIndex j := by
          intro h
          exact hij (topIndex_bijective.1 h)
        have hindex' : topIndex j ≠ topIndex i := Ne.symm hindex
        simp [Pi.single_apply, hij, hindex']
    rw [hone, Matrix.det_one, mul_one]
  exact LinearMap.congr_fun hmaps x

theorem exteriorPowerMap_coordinateMatrixMap_skewTopTwoFormPower
    (n : ℕ) (hcard : Fintype.card α = 2 * n)
    (P A : Matrix α α ℝ) :
    exteriorPower.map (Fintype.card α) (coordinateMatrixMap P)
        (skewTopTwoFormPower n hcard A) =
      skewTopTwoFormPower n hcard (P * A * P.transpose) := by
  apply Subtype.ext
  rw [coe_exteriorPower_map_coordinateMatrixMap]
  change ExteriorAlgebra.map (coordinateMatrixMap P) (skewTwoForm A ^ n) =
    skewTwoForm (P * A * P.transpose) ^ n
  rw [map_pow, exteriorMap_coordinateMatrixMap_skewTwoForm]

theorem skewPfaffian_congr
    (n : ℕ) (hcard : Fintype.card α = 2 * n)
    (P A : Matrix α α ℝ) :
    skewPfaffian n hcard (P * A * P.transpose) =
      P.det * skewPfaffian n hcard A := by
  have hcoeff := topExteriorCoefficient_map_coordinateMatrixMap P
    (skewTopTwoFormPower n hcard A)
  rw [exteriorPowerMap_coordinateMatrixMap_skewTopTwoFormPower] at hcoeff
  rw [skewPfaffian, skewPfaffian, hcoeff]
  ring

theorem topExterior_eq_smul_basis
    (x : ⋀[ℝ]^(Fintype.card α) (Coordinate α)) :
    x = topExteriorCoefficient x •
      (coordinateBasis.exteriorPower (Fintype.card α))
        (topPowerset (α := α)) := by
  let b := (coordinateBasis (α := α)).exteriorPower (Fintype.card α)
  apply b.repr.injective
  ext s
  have hs : s = topPowerset (α := α) := by
    apply Subtype.ext
    exact s.val.card_eq_iff_eq_univ.mp (by simp)
  subst s
  rw [exteriorPower.basis_repr_apply]
  simp [b, topExteriorCoefficient, topPowerset]

/- The first prototype of the direct-sum argument used two competing orders on
`Fin 2 ⊕ γ`.  The determinant proof below is carried out on `Fin (2 * n)`,
where the head and tail orders are canonical, so this prototype is deliberately
kept out of the elaborated development. -/
/-
section TailEmbedding

variable {γ : Type*} [Fintype γ] [LinearOrder γ]

noncomputable def sumOrderEquiv :
    (Fin 2 ⊕ γ) ≃ Fin (2 + Fintype.card γ) :=
  (Equiv.sumCongr (Equiv.refl (Fin 2))
    (Fintype.orderIsoFinOfCardEq γ rfl).symm.toEquiv).trans
      finSumFinEquiv

noncomputable local instance sumLinearOrder : LinearOrder (Fin 2 ⊕ γ) :=
  LinearOrder.lift' (sumOrderEquiv (γ := γ))
    (sumOrderEquiv (γ := γ)).injective

noncomputable def inrCoordinate :
    Coordinate γ →ₗ[ℝ] Coordinate (Fin 2 ⊕ γ) where
  toFun v := Sum.elim (fun _ => 0) v
  map_add' _ _ := by
    funext i
    cases i <;> simp
  map_smul' _ _ := by
    funext i
    cases i <;> simp

omit [Fintype γ] [LinearOrder γ] in
@[simp]
theorem inrCoordinate_apply_inl (v : Coordinate γ) (i : Fin 2) :
    inrCoordinate v (Sum.inl i) = 0 := rfl

omit [Fintype γ] [LinearOrder γ] in
@[simp]
theorem inrCoordinate_apply_inr (v : Coordinate γ) (i : γ) :
    inrCoordinate v (Sum.inr i) = v i := rfl

theorem inrCoordinate_basis (i : γ) :
    inrCoordinate (coordinateBasis i) =
      coordinateBasis (Sum.inr i : Fin 2 ⊕ γ) := by
  ext j
  cases j with
  | inl j =>
      rw [inrCoordinate_apply_inl]
      simp [coordinateBasis]
  | inr j =>
      rw [inrCoordinate_apply_inr]
      by_cases hij : i = j
      · subst j
        simp [coordinateBasis]
      · have hinr : (Sum.inr i : Fin 2 ⊕ γ) ≠ Sum.inr j := by
          exact fun h => hij (Sum.inr.inj h)
        have hinr' : (Sum.inr j : Fin 2 ⊕ γ) ≠ Sum.inr i := Ne.symm hinr
        simp [coordinateBasis, hij, hinr']

def headTerminals : Finset (Fin 2 ⊕ γ) :=
  {Sum.inl 0, Sum.inl 1}

def tailTerminals : Finset (Fin 2 ⊕ γ) :=
  Finset.univ.image Sum.inr

omit [Fintype γ] in
theorem headTerminals_card :
    (headTerminals (γ := γ)).card = 2 := by
  simp [headTerminals]

theorem tailTerminals_card :
    (tailTerminals (γ := γ)).card = Fintype.card γ := by
  rw [tailTerminals, Finset.card_image_of_injective _ Sum.inr_injective]
  simp

theorem head_tail_disjoint :
    Disjoint (headTerminals (γ := γ)) (tailTerminals (γ := γ)) := by
  rw [Finset.disjoint_left]
  intro x
  cases x <;> simp [headTerminals, tailTerminals]

theorem head_union_tail :
    headTerminals (γ := γ) ∪ tailTerminals (γ := γ) = Finset.univ := by
  ext x
  cases x with
  | inl i => fin_cases i <;> simp [headTerminals, tailTerminals]
  | inr i => simp [headTerminals, tailTerminals]

noncomputable def headPower :
    Set.powersetCard (Fin 2 ⊕ γ) 2 :=
  ⟨headTerminals, headTerminals_card⟩

noncomputable def tailPower :
    Set.powersetCard (Fin 2 ⊕ γ) (Fintype.card γ) :=
  ⟨tailTerminals, tailTerminals_card⟩

noncomputable def headOrderEmbedding :
    @OrderEmbedding (Fin 2) (Fin 2 ⊕ γ) instLEFin
      (sumLinearOrder (γ := γ)).toLE :=
  @OrderEmbedding.ofMapLEIff (Fin 2) (Fin 2 ⊕ γ) inferInstance
    (sumLinearOrder (γ := γ)).toPreorder (fun i => Sum.inl i) (by
    intro i j
    change sumOrderEquiv (γ := γ) (Sum.inl i) ≤
      sumOrderEquiv (γ := γ) (Sum.inl j) ↔ i ≤ j
    change i.val ≤ j.val ↔ i.val ≤ j.val
    rfl)

theorem headEnumeration
    (hcard : (headTerminals (γ := γ)).card = 2) :
    (headTerminals (γ := γ)).orderEmbOfFin hcard =
      headOrderEmbedding (γ := γ) := by
  exact Finset.orderEmbOfFin_unique' (f := headOrderEmbedding (γ := γ))
    hcard (fun i => by
      change Sum.inl i = Sum.inl 0 ∨ Sum.inl i = Sum.inl 1
      fin_cases i <;> simp)

theorem univEnumeration
    (hcard : (Finset.univ : Finset γ).card = Fintype.card γ) :
    (Finset.univ : Finset γ).orderEmbOfFin hcard =
      (Fintype.orderIsoFinOfCardEq γ rfl).toOrderEmbedding := by
  exact Finset.orderEmbOfFin_unique'
    (f := (Fintype.orderIsoFinOfCardEq γ rfl).toOrderEmbedding)
    hcard (fun i => Finset.mem_univ _)

noncomputable def tailOrderEmbedding :
    @OrderEmbedding (Fin (Fintype.card γ)) (Fin 2 ⊕ γ) instLEFin
      (sumLinearOrder (γ := γ)).toLE :=
  @OrderEmbedding.ofMapLEIff (Fin (Fintype.card γ)) (Fin 2 ⊕ γ)
    inferInstance (sumLinearOrder (γ := γ)).toPreorder
    (fun i => Sum.inr ((Fintype.orderIsoFinOfCardEq γ rfl) i)) (by
      intro i j
      change sumOrderEquiv (γ := γ)
          (Sum.inr ((Fintype.orderIsoFinOfCardEq γ rfl) i)) ≤
        sumOrderEquiv (γ := γ)
          (Sum.inr ((Fintype.orderIsoFinOfCardEq γ rfl) j)) ↔ i ≤ j
      simp [sumOrderEquiv])

theorem tailEnumeration
    (hcard : (tailTerminals (γ := γ)).card = Fintype.card γ) :
    (tailTerminals (γ := γ)).orderEmbOfFin hcard =
      tailOrderEmbedding (γ := γ) := by
  exact Finset.orderEmbOfFin_unique' (f := tailOrderEmbedding (γ := γ))
    hcard (fun i => by
      change ∃ a, Sum.inr a =
        Sum.inr ((Fintype.orderIsoFinOfCardEq γ rfl) i)
      exact ⟨_, rfl⟩)

theorem edgeWedge_head_eq_basis :
    edgeWedge (Sum.inl (0 : Fin 2) : Fin 2 ⊕ γ) (Sum.inl 1) =
      (coordinateBasis (α := Fin 2 ⊕ γ)).ExteriorAlgebra
        (headTerminals (γ := γ)) := by
  rw [edgeWedge_eq_ιMulti]
  rw [ExteriorAlgebra.basis_apply_ofCard
    (coordinateBasis (α := Fin 2 ⊕ γ)) headTerminals_card]
  simp only [ExteriorAlgebra.ιMulti_family]
  congr 1
  funext i
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply, headEnumeration]
  fin_cases i <;> rfl

theorem exteriorMap_inr_wedgeBasis_univ :
    ExteriorAlgebra.map inrCoordinate
        (wedgeBasis (α := γ) Finset.univ) =
      (coordinateBasis (α := Fin 2 ⊕ γ)).ExteriorAlgebra
        (tailTerminals (γ := γ)) := by
  rw [wedgeBasis]
  rw [ExteriorAlgebra.basis_apply_ofCard
      (coordinateBasis (α := γ))
        (show (Finset.univ : Finset γ).card = Fintype.card γ by simp),
    ExteriorAlgebra.basis_apply_ofCard
      (coordinateBasis (α := Fin 2 ⊕ γ)) tailTerminals_card]
  simp only [ExteriorAlgebra.ιMulti_family]
  rw [ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [inrCoordinate_basis]
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply,
    univEnumeration, tailEnumeration]
  rfl

end TailEmbedding
-/

end Submission.PfaffianDet
