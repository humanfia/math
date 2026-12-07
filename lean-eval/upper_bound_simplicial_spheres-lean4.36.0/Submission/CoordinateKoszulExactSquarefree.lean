import Submission.CoordinateKoszulExactRepeated

open BigOperators

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V}

attribute [local instance] Classical.propDecidable

/-! ### Squarefree multidegrees -/

/-- The induced subcomplex on the support of a raw multidegree. -/
def multidegreeInducedComplex
    (K : PreAbstractSimplicialComplex V) (α : Multiset V) :
    PreAbstractSimplicialComplex V :=
  DehnSommerville.FinitePolyhedron.deleteVerticesAbstract K
    ((Finset.univ : Finset V) \ α.toFinset)

omit [LinearOrder V] in
lemma augFace_multidegreeInducedComplex_subset
    (K : PreAbstractSimplicialComplex V) (α : Multiset V)
    {r : ℕ}
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    τ.1.1 ⊆ α.toFinset := by
  by_cases hr : r = 0
  · have hτ : τ.1.1 = ∅ := Finset.card_eq_zero.mp (hr ▸ τ.1.2)
    simp [hτ]
  · have hτD : τ.1.1 ∈ (multidegreeInducedComplex K α).faces :=
      τ.2.resolve_left hr
    have hdisjoint :
        Disjoint τ.1.1
          ((Finset.univ : Finset V) \ α.toFinset) :=
      (DehnSommerville.FinitePolyhedron.mem_deleteVerticesAbstract_faces K
          ((Finset.univ : Finset V) \ α.toFinset) τ.1.1).mp
        hτD |>.2
    intro v hv
    by_contra hvα
    exact (Finset.disjoint_left.mp hdisjoint) hv
      (by simp [hvα])

/-- The exterior index complementary to one augmented face in an induced
subcomplex. -/
def inducedFaceComplementWedge
    (K : PreAbstractSimplicialComplex V) (α : Multiset V)
    {r p : ℕ} (hcard : α.toFinset.card = p + r)
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    Set.powersetCard V p :=
  ⟨α.toFinset \ τ.1.1, by
    change (α.toFinset \ τ.1.1).card = p
    rw [Finset.card_sdiff_of_subset
      (augFace_multidegreeInducedComplex_subset K α τ),
      hcard, τ.1.2]
    omega⟩

/-- An augmented induced face, viewed as a squarefree face-ring monomial. -/
def inducedAugFaceMonomial
    (K : PreAbstractSimplicialComplex V) (α : Multiset V)
    {r : ℕ}
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    FaceMonomial K r := by
  refine ⟨⟨τ.1.1.1, τ.1.2⟩, ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    have hτD : τ.1.1 ∈ (multidegreeInducedComplex K α).faces :=
      τ.2.resolve_left hr
    have hτK :
        τ.1.1 ∈ K.faces :=
      (DehnSommerville.FinitePolyhedron.mem_deleteVerticesAbstract_faces K
          ((Finset.univ : Finset V) \ α.toFinset) τ.1.1).mp
        hτD |>.1
    have hsupp :
        monomialSupport
            (⟨τ.1.1.1, τ.1.2⟩ : Sym V r) =
          τ.1.1 := by
      ext v
      simp [monomialSupport]
      exact Iff.rfl
    rw [hsupp]
    exact hτK

omit [LinearOrder V] in
@[simp]
lemma inducedAugFaceMonomial_support
    (K : PreAbstractSimplicialComplex V) (α : Multiset V)
    {r : ℕ}
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    monomialSupport (inducedAugFaceMonomial K α τ).1 = τ.1.1 := by
  ext v
  simp [inducedAugFaceMonomial, monomialSupport]
  exact Iff.rfl

omit [Fintype V] in
lemma toFinset_val_eq_of_nodup
    (α : Multiset V) (hα : α.Nodup) :
    α.toFinset.1 = α := by
  rw [Multiset.ext]
  intro v
  rw [Multiset.nodup_iff_count_eq_one] at hα
  by_cases hv : v ∈ α
  · rw [hα v hv]
    simp [hv]
  · have hzero : α.count v = 0 := Multiset.count_eq_zero.mpr hv
    rw [hzero]
    simp [hv]

lemma rawKoszulMultidegree_inducedFace
    (K : PreAbstractSimplicialComplex V) (α : Multiset V)
    (hα : α.Nodup)
    {r p : ℕ} (hcard : α.toFinset.card = p + r)
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    rawKoszulMultidegree
        (inducedFaceComplementWedge K α hcard τ)
        (inducedAugFaceMonomial K α τ) = α := by
  rw [rawKoszulMultidegree]
  change
    (α.toFinset \ τ.1.1).1 + τ.1.1.1 = α
  conv_rhs => rw [← toFinset_val_eq_of_nodup α hα]
  rw [Multiset.ext]
  intro v
  have hsub :=
    augFace_multidegreeInducedComplex_subset K α τ
  by_cases hvτ : v ∈ τ.1.1
  · have hvα : v ∈ α.toFinset := hsub hvτ
    have hτcount : τ.1.1.1.count v = 1 :=
      Multiset.count_eq_one_of_mem τ.1.1.2 hvτ
    have hαcount : α.toFinset.1.count v = 1 :=
      Multiset.count_eq_one_of_mem α.toFinset.2 hvα
    change α.dedup.count v = 1 at hαcount
    simp [hτcount, hαcount]
  · simp [hvτ]

omit [Fintype V] [LinearOrder V] in
lemma ringMonomial_nodup_of_squarefree_multidegree
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (I : Set.powersetCard V p) (m : FaceMonomial K r)
    (htotal : rawKoszulMultidegree I m = α) :
    (m.1 : Multiset V).Nodup := by
  have hle :
      (m.1 : Multiset V) ≤ rawKoszulMultidegree I m := by
    exact Multiset.le_add_left _ _
  have hleα : (m.1 : Multiset V) ≤ α := htotal ▸ hle
  exact Multiset.nodup_of_le hleα hα

omit [Fintype V] [LinearOrder V] in
lemma ringMonomial_support_subset_multidegree
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V)
    (I : Set.powersetCard V p) (m : FaceMonomial K r)
    (htotal : rawKoszulMultidegree I m = α) :
    monomialSupport m.1 ⊆ α.toFinset := by
  intro v hv
  rw [Multiset.mem_toFinset]
  rw [← htotal, rawKoszulMultidegree]
  exact Multiset.mem_add.mpr
    (Or.inr (mem_monomialSupport.mp hv))

/-- A basis coordinate in a squarefree multidegree determines its ring
support as an augmented face of the induced subcomplex. -/
def koszulBasisInducedAugFace
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (I : Set.powersetCard V p) (m : FaceMonomial K r)
    (htotal : rawKoszulMultidegree I m = α) :
    CarrierProto.AugFace
      (multidegreeInducedComplex K α) r := by
  let s := monomialSupport m.1
  have hmNodup :
      (m.1 : Multiset V).Nodup :=
    ringMonomial_nodup_of_squarefree_multidegree
      α hα I m htotal
  have hscard : s.card = r := by
    dsimp only [s]
    rw [monomialSupport, Multiset.toFinset_card_of_nodup hmNodup]
    exact m.1.property
  let σ : Set.powersetCard V r := ⟨s, hscard⟩
  refine ⟨σ, ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    rw [multidegreeInducedComplex,
      DehnSommerville.FinitePolyhedron.mem_deleteVerticesAbstract_faces]
    constructor
    · exact m.2.resolve_left hr
    · rw [Finset.disjoint_left]
      intro v hvs hvoutside
      have hvα :=
        ringMonomial_support_subset_multidegree α I m htotal hvs
      simp [hvα] at hvoutside

lemma inducedAugFaceMonomial_basis
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (I : Set.powersetCard V p) (m : FaceMonomial K r)
    (htotal : rawKoszulMultidegree I m = α) :
    inducedAugFaceMonomial K α
        (koszulBasisInducedAugFace K α hα I m htotal) = m := by
  apply Subtype.ext
  apply Sym.ext
  let hmNodup :
      (m.1 : Multiset V).Nodup :=
    ringMonomial_nodup_of_squarefree_multidegree
      α hα I m htotal
  change (monomialSupport m.1).1 = (m.1 : Multiset V)
  exact toFinset_val_eq_of_nodup (m.1 : Multiset V) hmNodup

omit [LinearOrder V] in
lemma inducedFaceComplementWedge_basis
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + r)
    (I : Set.powersetCard V p) (m : FaceMonomial K r)
    (htotal : rawKoszulMultidegree I m = α) :
    inducedFaceComplementWedge K α hcard
        (koszulBasisInducedAugFace K α hα I m htotal) = I := by
  apply Subtype.ext
  ext v
  have hmNodup :=
    ringMonomial_nodup_of_squarefree_multidegree
      α hα I m htotal
  have htotalCount := congrArg (Multiset.count v) htotal
  simp only [rawKoszulMultidegree, Multiset.count_add] at htotalCount
  have hαcount : α.count v ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hα v
  change
    v ∈ α.toFinset \ monomialSupport m.1 ↔
      v ∈ (I : Finset V)
  simp only [Finset.mem_sdiff, Multiset.mem_toFinset,
    mem_monomialSupport]
  constructor
  · rintro ⟨hvα, hvm⟩
    have hmzero : (m.1 : Multiset V).count v = 0 :=
      Multiset.count_eq_zero.mpr hvm
    rw [hmzero, add_zero] at htotalCount
    have hIpos : 0 < (I : Finset V).1.count v := by
      rw [htotalCount]
      exact Multiset.count_pos.mpr hvα
    simpa using Multiset.count_pos.mp hIpos
  · intro hvI
    have hIcount : (I : Finset V).1.count v = 1 := by
      exact Multiset.count_eq_one_of_mem (I : Finset V).2 hvI
    have hvα : v ∈ α := by
      rw [← htotal]
      exact Multiset.mem_add.mpr
        (Or.inl (by simpa using hvI))
    refine ⟨hvα, ?_⟩
    intro hvm
    have hmpos : 0 < (m.1 : Multiset V).count v :=
      Multiset.count_pos.mpr hvm
    rw [hIcount] at htotalCount
    omega

lemma koszulBasisInducedAugFace_induced
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + r)
    (τ : CarrierProto.AugFace
      (multidegreeInducedComplex K α) r) :
    koszulBasisInducedAugFace K α hα
        (inducedFaceComplementWedge K α hcard τ)
        (inducedAugFaceMonomial K α τ)
        (rawKoszulMultidegree_inducedFace K α hα hcard τ) = τ := by
  apply Subtype.ext
  apply Subtype.ext
  exact inducedAugFaceMonomial_support K α τ

/-- Basis coordinates in one squarefree raw multidegree component. -/
def SquarefreeKoszulBasis
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (r p : ℕ) :=
  {z : Set.powersetCard V p × FaceMonomial K r //
    rawKoszulMultidegree z.1 z.2 = α}

noncomputable instance squarefreeKoszulBasisFintype
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (r p : ℕ) :
    Fintype (SquarefreeKoszulBasis K α r p) := by
  unfold SquarefreeKoszulBasis
  infer_instance

/-- A squarefree Koszul basis coordinate is equivalently an augmented face
of the induced subcomplex on its multidegree support. -/
def squarefreeKoszulBasisEquivInducedAugFace
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (hα : α.Nodup)
    (hcard : α.toFinset.card = p + r) :
    SquarefreeKoszulBasis K α r p ≃
      CarrierProto.AugFace
        (multidegreeInducedComplex K α) r where
  toFun z :=
    koszulBasisInducedAugFace K α hα z.1.1 z.1.2 z.2
  invFun τ :=
    ⟨(inducedFaceComplementWedge K α hcard τ,
        inducedAugFaceMonomial K α τ),
      rawKoszulMultidegree_inducedFace K α hα hcard τ⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact inducedFaceComplementWedge_basis
        K α hα hcard z.1.1 z.1.2 z.2
    · exact inducedAugFaceMonomial_basis
        K α hα z.1.1 z.1.2 z.2
  right_inv τ :=
    koszulBasisInducedAugFace_induced K α hα hcard τ

/-- Expanding in the basis coordinates identifies the abstract range of the
raw-multidegree projection with finitely supported functions on precisely the
basis pairs having that multidegree. -/
def squarefreeKoszulBasisComponentEquiv
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (r p : ℕ) :
    (SquarefreeKoszulBasis K α r p →₀ ℚ) ≃ₗ[ℚ]
      RawKoszulMultidegreeComponent K r p α where
  toFun f :=
    ⟨fun I =>
        Finsupp.equivFunOnFinite.symm fun m =>
          if htotal : rawKoszulMultidegree I m = α then
            f ⟨(I, m), htotal⟩
          else 0,
      (mem_rawKoszulMultidegreeComponent_iff K r p α _).2 (by
        funext I
        ext m
        simp only [rawKoszulMultidegreeProjection_apply,
          Finsupp.coe_equivFunOnFinite_symm]
        split_ifs <;> rfl)⟩
  invFun x :=
    Finsupp.equivFunOnFinite.symm fun z =>
      x.1 z.1.1 z.1.2
  left_inv f := by
    apply Finsupp.ext
    intro z
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [dif_pos z.2]
    apply congrArg f
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    funext I
    ext m
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    by_cases htotal : rawKoszulMultidegree I m = α
    · rw [dif_pos htotal]
    · rw [dif_neg htotal]
      have hx :=
        (mem_rawKoszulMultidegreeComponent_iff K r p α x.1).mp x.2
      have hcoord := congrArg (fun y => y I m) hx
      rw [rawKoszulMultidegreeProjection_apply,
        if_neg htotal] at hcoord
      exact hcoord
  map_add' f g := by
    apply Subtype.ext
    funext I
    ext m
    simp only [Submodule.coe_add, Finsupp.coe_equivFunOnFinite_symm,
      Pi.add_apply, Finsupp.add_apply]
    by_cases htotal : rawKoszulMultidegree I m = α
    · simp only [dif_pos htotal]
      rfl
    · simp only [dif_neg htotal, add_zero]
  map_smul' a f := by
    apply Subtype.ext
    funext I
    ext m
    simp only [Submodule.coe_smul, Finsupp.coe_equivFunOnFinite_symm,
      Pi.smul_apply, Finsupp.smul_apply]
    by_cases htotal : rawKoszulMultidegree I m = α
    · simp only [dif_pos htotal]
      rfl
    · simp only [dif_neg htotal, smul_zero]

end

end Submission.Helpers.FaceRing
