import Submission.CoordinateKoszulExactSquarefree

open BigOperators

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V}

attribute [local instance] Classical.propDecidable

/-- Forgetting the harmless diagonal signs, a squarefree component is the
augmented chain space of the induced subcomplex in the complementary
cardinality. -/
noncomputable def squarefreeComponentEquivInducedChain
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + r) :
    RawKoszulMultidegreeComponent K r p α ≃ₗ[ℚ]
      CarrierProto.Chain
        (multidegreeInducedComplex K α) r :=
  (squarefreeKoszulBasisComponentEquiv K α r p).symm ≪≫ₗ
    Finsupp.domLCongr
      (squarefreeKoszulBasisEquivInducedAugFace K α hα hcard)

@[simp]
lemma squarefreeComponentEquivInducedChain_apply
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + r)
    (x : RawKoszulMultidegreeComponent K r p α)
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    squarefreeComponentEquivInducedChain K α hα hcard x τ =
      x.1 (inducedFaceComplementWedge K α hcard τ)
        (inducedAugFaceMonomial K α τ) := by
  simp only [squarefreeComponentEquivInducedChain,
    LinearEquiv.trans_apply,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    squarefreeKoszulBasisComponentEquiv]
  change
    (Finsupp.equivMapDomain
        (squarefreeKoszulBasisEquivInducedAugFace K α hα hcard)
        (Finsupp.equivFunOnFinite.symm fun z => x.1 z.1.1 z.1.2)) τ = _
  simp only [Finsupp.equivMapDomain_apply]
  rfl

omit [Fintype V] in
lemma faceDrop_val_eq_erase
    {L : PreAbstractSimplicialComplex V} {r : ℕ}
    (σ : CarrierProto.AugFace L (r + 1))
    (i : Fin (r + 1)) :
    (CarrierProto.faceDrop σ i).1.1 =
      σ.1.1.erase
        ((Set.powersetCard.ofFinEmbEquiv.symm σ.1) i) := by
  let e : Fin (r + 1) ↪o V :=
    Set.powersetCard.ofFinEmbEquiv.symm σ.1
  ext v
  change
    v ∈ Set.powersetCard.ofFinEmbEquiv
        ((Fin.succAboveOrderEmb i).trans e) ↔
      v ∈ σ.1.1.erase (e i)
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    exact
      ⟨e.injective.ne (Fin.succAbove_ne i j),
        Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          σ.1 (e (i.succAbove j)) |>.mp ⟨i.succAbove j, rfl⟩⟩
  · rintro ⟨hne, hvσ⟩
    obtain ⟨j, hj⟩ :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        σ.1 v).mpr hvσ
    obtain ⟨k, hk⟩ :
        ∃ k, i.succAbove k = j := by
      apply Fin.exists_succAbove_eq
      intro hji
      apply hne
      rw [← hj, hji]
    refine ⟨k, ?_⟩
    change e (i.succAbove k) = v
    rw [hk, hj]

omit [Fintype V] in
lemma card_filter_lt_orderEmbOfFin_exact
    (s : Finset V) {r : ℕ} (hs : s.card = r)
    (i : Fin r) :
    (s.filter (· < s.orderEmbOfFin hs i)).card = i := by
  let e : Fin r ↪o V := s.orderEmbOfFin hs
  have hsimage : Finset.image e Finset.univ = s := by
    ext v
    have hv := congrArg (fun u : Finset V => v ∈ u)
      (s.image_orderEmbOfFin_univ hs)
    exact Iff.of_eq (by
      simpa only [e, Finset.mem_image, Finset.mem_univ, true_and] using hv)
  calc
    (s.filter (· < s.orderEmbOfFin hs i)).card =
        ((Finset.image e Finset.univ).filter (· < e i)).card := by
      rw [hsimage]
    _ = (Finset.image e
          (Finset.univ.filter fun j => e j < e i)).card := by
      rw [Finset.filter_image]
    _ = (Finset.univ.filter fun j : Fin r => e j < e i).card := by
      exact Finset.card_image_of_injective _ e.injective
    _ = (Finset.univ.filter fun j : Fin r => j < i).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        OrderEmbedding.lt_iff_lt]
    _ = i := by
      simp only [Finset.filter_gt_eq_Iio, Fin.card_Iio]

omit [Fintype V] in
lemma card_filter_lt_augFaceVertex
    {L : PreAbstractSimplicialComplex V} {r : ℕ}
    (σ : CarrierProto.AugFace L r)
    (i : Fin r) :
    (σ.1.1.filter
      (· < (Set.powersetCard.ofFinEmbEquiv.symm σ.1) i)).card = i := by
  simpa [Set.powersetCard.ofFinEmbEquiv_symm_apply] using
    card_filter_lt_orderEmbOfFin_exact σ.1.1 σ.1.2 i

lemma inducedFaceComplementWedge_faceDrop
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) {r p : ℕ}
    (hcard : α.toFinset.card = p + (r + 1))
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) (r + 1))
    (i : Fin (r + 1)) :
    inducedFaceComplementWedge K α (by omega)
        (CarrierProto.faceDrop τ i) =
      insertWedgeIndex
        (inducedFaceComplementWedge K α hcard τ)
        ((Set.powersetCard.ofFinEmbEquiv.symm τ.1) i) (by
          have hvτ :
              (Set.powersetCard.ofFinEmbEquiv.symm τ.1) i ∈ τ.1.1 :=
            Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
              τ.1 _ |>.mp ⟨i, rfl⟩
          intro h
          exact (Finset.mem_sdiff.mp h).2 hvτ) := by
  apply Subtype.ext
  simp only [inducedFaceComplementWedge, insertWedgeIndex]
  rw [faceDrop_val_eq_erase]
  ext v
  have hτsub :=
    augFace_multidegreeInducedComplex_subset K α τ
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hvα, hvne⟩
    by_cases hv :
        v = (Set.powersetCard.ofFinEmbEquiv.symm τ.1) i
    · exact Or.inl hv
    · exact Or.inr ⟨hvα, fun hvτ => hvne ⟨hv, hvτ⟩⟩
  · rintro (rfl | ⟨hvα, hvτ⟩)
    · exact
        ⟨hτsub
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
              τ.1 _ |>.mp ⟨i, rfl⟩),
          by simp⟩
    · exact ⟨hvα, fun herase => hvτ herase.2⟩

lemma inducedAugFaceMonomial_faceDrop
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) {r : ℕ}
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) (r + 1))
    (i : Fin (r + 1)) :
    inducedAugFaceMonomial K α
        (CarrierProto.faceDrop τ i) =
      eraseFaceMonomial K (inducedAugFaceMonomial K α τ)
        ((Set.powersetCard.ofFinEmbEquiv.symm τ.1) i) (by
          change
            (Set.powersetCard.ofFinEmbEquiv.symm τ.1) i ∈ τ.1.1.1
          exact
            Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
              τ.1 _ |>.mp ⟨i, rfl⟩) := by
  apply Subtype.ext
  apply Sym.ext
  change
    (CarrierProto.faceDrop τ i).1.1.1 =
      τ.1.1.1.erase
        ((Set.powersetCard.ofFinEmbEquiv.symm τ.1) i)
  rw [faceDrop_val_eq_erase]
  simp

lemma card_filter_lt_sdiff_add_face
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) {r : ℕ}
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r)
    (v : V) :
    ((α.toFinset \ τ.1.1).filter (· < v)).card +
        (τ.1.1.filter (· < v)).card =
      (α.toFinset.filter (· < v)).card := by
  have hsub :
      τ.1.1.filter (· < v) ⊆ α.toFinset.filter (· < v) :=
    fun w hw => by
      exact Finset.mem_filter.mpr
        ⟨augFace_multidegreeInducedComplex_subset K α τ
            (Finset.mem_filter.mp hw).1,
          (Finset.mem_filter.mp hw).2⟩
  have hdiff :
      (α.toFinset \ τ.1.1).filter (· < v) =
        α.toFinset.filter (· < v) \ τ.1.1.filter (· < v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hwα, hwτ⟩, hwv⟩
      exact ⟨⟨hwα, hwv⟩, fun h => hwτ h.1⟩
    · rintro ⟨⟨hwα, hwv⟩, hwτ⟩
      exact ⟨⟨hwα, fun h => hwτ ⟨h, hwv⟩⟩, hwv⟩
  have hcardle :
      (τ.1.1.filter (· < v)).card ≤
        (α.toFinset.filter (· < v)).card :=
    Finset.card_le_card hsub
  rw [hdiff, Finset.card_sdiff_of_subset hsub]
  omega

/-- The diagonal sign which identifies the squarefree Koszul component with
the augmented cochain complex of its induced subcomplex.  The exponent is the
sum of the ranks, inside the fixed multidegree support, of the vertices in the
ring face. -/
def inducedFaceKoszulSign
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) {r : ℕ}
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) : ℚ :=
  (-1 : ℚ) ^
    ∑ v ∈ τ.1.1, (α.toFinset.filter (· < v)).card

lemma inducedFaceKoszulSign_boundary
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) {r p : ℕ}
    (hcard : α.toFinset.card = p + (r + 1))
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) (r + 1))
    (i : Fin (r + 1)) :
    inducedFaceKoszulSign K α τ *
        insertWedgeSign
          (inducedFaceComplementWedge K α hcard τ)
          ((Set.powersetCard.ofFinEmbEquiv.symm τ.1) i) =
      (-1 : ℚ) ^ (i : ℕ) *
        inducedFaceKoszulSign K α
          (CarrierProto.faceDrop τ i) := by
  let v : V := (Set.powersetCard.ofFinEmbEquiv.symm τ.1) i
  have hvτ : v ∈ τ.1.1 :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      τ.1 v |>.mp ⟨i, rfl⟩
  let A : ℕ :=
    ∑ w ∈ τ.1.1.erase v,
      (α.toFinset.filter (· < w)).card
  let B : ℕ :=
    ((α.toFinset \ τ.1.1).filter (· < v)).card
  have hfaceRank :
      (τ.1.1.filter (· < v)).card = i := by
    exact card_filter_lt_augFaceVertex τ i
  have hsupportRank :
      (α.toFinset.filter (· < v)).card = B + (i : ℕ) := by
    have hpartition :=
      card_filter_lt_sdiff_add_face K α τ v
    dsimp only [B]
    omega
  have hsum :
      (∑ w ∈ τ.1.1,
          (α.toFinset.filter (· < w)).card) =
        A + (α.toFinset.filter (· < v)).card := by
    dsimp only [A]
    exact (Finset.sum_erase_add _ _ hvτ).symm
  have hsign :
      insertWedgeSign
          (inducedFaceComplementWedge K α hcard τ)
          ((Set.powersetCard.ofFinEmbEquiv.symm τ.1) i) =
        (-1 : ℚ) ^ B := by
    rw [insertWedgeSign]
    apply congrArg (fun n : ℕ => (-1 : ℚ) ^ n)
    apply congrArg Finset.card
    dsimp only [B, v]
    ext w
    simp only [inducedFaceComplementWedge, Finset.mem_filter,
      Finset.mem_sdiff]
  rw [inducedFaceKoszulSign, hsign,
    inducedFaceKoszulSign, faceDrop_val_eq_erase]
  have hB : (-1 : ℚ) ^ B * (-1 : ℚ) ^ B = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  dsimp only [A, v] at hsum hsupportRank ⊢
  rw [hsum, hsupportRank]
  simp only [pow_add]
  generalize hq : (-1 : ℚ) ^ B = q
      at hB ⊢
  calc
    _ =
        (q * q) *
            (((-1 : ℚ) ^
                (∑ w ∈ τ.1.1.erase
                    ((Set.powersetCard.ofFinEmbEquiv.symm τ.1) i),
                  (α.toFinset.filter (· < w)).card)) *
              ((-1 : ℚ) ^ (i : ℕ))) := by
          ring
    _ = _ := by
      rw [hB, one_mul]
      ring

lemma inducedFaceKoszulSign_mul_self
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) {r : ℕ}
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    inducedFaceKoszulSign K α τ * inducedFaceKoszulSign K α τ = 1 := by
  rw [inducedFaceKoszulSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma inducedFaceKoszulSign_ne_zero
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) {r : ℕ}
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    inducedFaceKoszulSign K α τ ≠ 0 := by
  simp [inducedFaceKoszulSign]

/-- Rescale every induced-face basis vector by its Koszul comparison sign. -/
noncomputable def inducedChainSignMap
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (r : ℕ) :
    CarrierProto.Chain
        (multidegreeInducedComplex K α) r →ₗ[ℚ]
      CarrierProto.Chain
        (multidegreeInducedComplex K α) r :=
  Finsupp.linearCombination ℚ fun τ =>
    inducedFaceKoszulSign K α τ • Finsupp.single τ 1

@[simp]
lemma inducedChainSignMap_apply
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (r : ℕ)
    (x : CarrierProto.Chain
      (multidegreeInducedComplex K α) r)
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    inducedChainSignMap K α r x τ =
      inducedFaceKoszulSign K α τ * x τ := by
  induction x using Finsupp.induction with
  | zero =>
      simp [inducedChainSignMap]
  | single_add σ a x _hσ _ha ih =>
      rw [map_add, Finsupp.add_apply, ih]
      rw [show Finsupp.single σ a =
        a • Finsupp.single σ 1 by simp, map_smul,
        Finsupp.smul_apply]
      rw [inducedChainSignMap,
        Finsupp.linearCombination_single, one_smul]
      simp only [Finsupp.smul_apply,
        Finsupp.single_apply]
      by_cases hστ : σ = τ
      · subst σ
        simp [mul_add, mul_comm]
      · simp [hστ]

lemma inducedChainSignMap_involutive
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (r : ℕ)
    (x : CarrierProto.Chain
      (multidegreeInducedComplex K α) r) :
    inducedChainSignMap K α r
        (inducedChainSignMap K α r x) = x := by
  apply Finsupp.ext
  intro τ
  rw [inducedChainSignMap_apply, inducedChainSignMap_apply,
    ← mul_assoc, inducedFaceKoszulSign_mul_self, one_mul]

/-- The sign rescaling is an involutive linear equivalence. -/
noncomputable def inducedChainSignEquiv
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (r : ℕ) :
    CarrierProto.Chain
        (multidegreeInducedComplex K α) r ≃ₗ[ℚ]
      CarrierProto.Chain
        (multidegreeInducedComplex K α) r where
  toFun := inducedChainSignMap K α r
  invFun := inducedChainSignMap K α r
  left_inv := inducedChainSignMap_involutive K α r
  right_inv := inducedChainSignMap_involutive K α r
  map_add' := map_add _
  map_smul' := map_smul _

/-- With the comparison sign included, a squarefree Koszul component is the
dual augmented chain space of the induced subcomplex. -/
noncomputable def squarefreeComponentEquivInducedCochain
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + r) :
    RawKoszulMultidegreeComponent K r p α ≃ₗ[ℚ]
      Module.Dual ℚ
        (CarrierProto.Chain
          (multidegreeInducedComplex K α) r) :=
  squarefreeComponentEquivInducedChain K α hα hcard ≪≫ₗ
    inducedChainSignEquiv K α r ≪≫ₗ
      (Finsupp.basisSingleOne :
        Module.Basis
          (CarrierProto.AugFace
            (multidegreeInducedComplex K α) r)
          ℚ
          (CarrierProto.Chain
            (multidegreeInducedComplex K α) r)).toDualEquiv

@[simp]
lemma squarefreeComponentEquivInducedCochain_apply
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + r)
    (x : RawKoszulMultidegreeComponent K r p α)
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    squarefreeComponentEquivInducedCochain K α hα hcard x
        (Finsupp.single τ 1) =
      inducedFaceKoszulSign K α τ *
        x.1 (inducedFaceComplementWedge K α hcard τ)
          (inducedAugFaceMonomial K α τ) := by
  rw [squarefreeComponentEquivInducedCochain,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Module.Basis.toDualEquiv_apply]
  rw [show Finsupp.single τ 1 =
      (Finsupp.basisSingleOne :
        Module.Basis
          (CarrierProto.AugFace
            (multidegreeInducedComplex K α) r)
          ℚ
          (CarrierProto.Chain
            (multidegreeInducedComplex K α) r)) τ by
      simp,
    Module.Basis.toDual_eq_repr]
  change
    inducedChainSignEquiv K α r
        (squarefreeComponentEquivInducedChain K α hα hcard x) τ = _
  simp [inducedChainSignEquiv]

lemma rawKoszulMultidegreeComponentBoundary_inducedFace_apply
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (_hα : α.Nodup)
    (hcard : α.toFinset.card = p + (r + 1))
    (x : RawKoszulMultidegreeComponent K r (p + 1) α)
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) (r + 1)) :
    (rawKoszulMultidegreeComponentBoundary K r p α x).1
        (inducedFaceComplementWedge K α hcard τ)
        (inducedAugFaceMonomial K α τ) =
      ∑ i : Fin (r + 1),
        insertWedgeSign
            (inducedFaceComplementWedge K α hcard τ)
            ((Set.powersetCard.ofFinEmbEquiv.symm τ.1) i) *
          x.1
            (inducedFaceComplementWedge K α (by omega)
              (CarrierProto.faceDrop τ i))
            (inducedAugFaceMonomial K α
              (CarrierProto.faceDrop τ i)) := by
  let J := inducedFaceComplementWedge K α hcard τ
  let t := inducedAugFaceMonomial K α τ
  change
    bigradedKoszulBoundary K coordinateCoefficients r p x.1 J t = _
  rw [bigradedKoszulBoundary_apply]
  have hcoeff (g : V → Piece K (r + 1)) :
      ((∑ v, g v) : Piece K (r + 1)) t = ∑ v, g v t := by
    simpa only [Finset.sum_apply] using
      congrFun (Finsupp.coe_finsetSum Finset.univ g) t
  rw [hcoeff]
  simp only [mulLinear_coordinateCoefficients]
  let fV : V → ℚ := fun v =>
    if hvJ : v ∉ (J : Finset V) then
      insertWedgeSign J v *
        (if hvt : v ∈ t.1 then
          x.1 (insertWedgeIndex J v hvJ)
            (eraseFaceMonomial K t v hvt)
        else 0)
    else 0
  have hterm (v : V) :
      ((if hvJ : v ∉ (J : Finset V) then
          insertWedgeSign J v •
            mulVertex K v r (x.1 (insertWedgeIndex J v hvJ))
        else 0) : Piece K (r + 1)) t = fV v := by
    by_cases hvJ : v ∉ (J : Finset V)
    · simp only [dif_pos hvJ, fV, Finsupp.smul_apply,
        smul_eq_mul, mulVertex_apply]
    · simp only [dif_neg hvJ, fV, Finsupp.zero_apply]
  simp_rw [hterm]
  change (∑ v, fV v) = _
  rw [← Finset.sum_subset (Finset.subset_univ τ.1.1)]
  · rw [← τ.1.1.map_orderEmbOfFin_univ τ.1.2,
      Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _hi
    let vi : V :=
      (τ.1.1.orderEmbOfFin τ.1.2).toEmbedding i
    have hviτ :
        vi ∈ τ.1.1 := by
      dsimp only [vi]
      exact Finset.orderEmbOfFin_mem τ.1.1 τ.1.2 i
    have hviJ :
        vi ∉ (J : Finset V) := by
      intro h
      change
        vi ∈ α.toFinset \ τ.1.1 at h
      exact (Finset.mem_sdiff.mp h).2 hviτ
    have hvit :
        vi ∈ t.1 := by
      simp [t, inducedAugFaceMonomial, hviτ]
    change fV vi = _
    simp only [fV, dif_pos hviJ, dif_pos hvit]
    have he :
        vi =
          (Set.powersetCard.ofFinEmbEquiv.symm τ.1) i := by
      simp [vi, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    dsimp only [J, t]
    simp only [he]
    rw [← inducedFaceComplementWedge_faceDrop K α hcard τ i,
      ← inducedAugFaceMonomial_faceDrop K α τ i]
  · intro v _hvbig hvnot
    have hvτ : v ∉ τ.1.1 := hvnot
    have hvt : v ∉ t.1 := by
      simpa [t, inducedAugFaceMonomial] using hvτ
    by_cases hvJ : v ∉ (J : Finset V)
    · simp only [fV, dif_pos hvJ, dif_neg hvt, mul_zero]
    · simp only [fV, dif_neg hvJ]

lemma squarefreeComponent_boundary_compatibility
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + (r + 1))
    (x : RawKoszulMultidegreeComponent K r (p + 1) α) :
    squarefreeComponentEquivInducedCochain K α hα hcard
        (rawKoszulMultidegreeComponentBoundary K r p α x) =
      (CarrierProto.boundary
        (multidegreeInducedComplex K α) r).dualMap
        (squarefreeComponentEquivInducedCochain K α hα
          (by omega) x) := by
  apply LinearMap.ext
  intro z
  induction z using Finsupp.induction with
  | zero =>
      simp
  | single_add τ a z _hτ _ha ih =>
      rw [map_add, map_add, ih]
      congr 1
      rw [show Finsupp.single τ a =
        a • Finsupp.single τ 1 by simp, map_smul, map_smul]
      congr 1
      rw [squarefreeComponentEquivInducedCochain_apply,
        rawKoszulMultidegreeComponentBoundary_inducedFace_apply
          K α hα hcard x τ]
      rw [LinearMap.dualMap_apply,
        CarrierProto.boundary,
        Finsupp.linearCombination_single, one_smul,
        CarrierProto.boundaryBasis,
        map_sum]
      simp only [map_smul,
        squarefreeComponentEquivInducedCochain_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      let y : ℚ :=
        x.1
          (inducedFaceComplementWedge K α (by omega)
            (CarrierProto.faceDrop τ i))
          (inducedAugFaceMonomial K α
            (CarrierProto.faceDrop τ i))
      change
        inducedFaceKoszulSign K α τ *
              (insertWedgeSign
                  (inducedFaceComplementWedge K α hcard τ)
                  ((Set.powersetCard.ofFinEmbEquiv.symm τ.1) i) * y) =
          (-1 : ℚ) ^ (i : ℕ) *
            (inducedFaceKoszulSign K α
              (CarrierProto.faceDrop τ i) * y)
      rw [← mul_assoc,
        inducedFaceKoszulSign_boundary K α hcard τ i]
      ring

end

end Submission.Helpers.FaceRing
