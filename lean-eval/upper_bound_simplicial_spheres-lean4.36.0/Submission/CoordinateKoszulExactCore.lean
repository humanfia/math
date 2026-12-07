import Submission.CoordinateKoszul
import Submission.FaceRingKoszulBigraded

open BigOperators

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V}

attribute [local instance] Classical.propDecidable

omit [Fintype V] in
lemma insertWedgeSign_cross {p : ℕ}
    (J : Set.powersetCard V p) (i v : V)
    (hi : i ∉ (J : Finset V)) (hv : v ∉ (J : Finset V))
    (hiv : i ≠ v) :
    insertWedgeSign (insertWedgeIndex J v hv) i *
        insertWedgeSign (insertWedgeIndex J i hi) v =
      -(insertWedgeSign J v * insertWedgeSign J i) := by
  have hswap := insertWedgeSign_swap J i v hi hv hiv
  have hleft :
      insertWedgeSign J i * insertWedgeSign J i = 1 := by
    rw [insertWedgeSign, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hright :
      insertWedgeSign (insertWedgeIndex J v hv) i *
          insertWedgeSign (insertWedgeIndex J v hv) i = 1 := by
    rw [insertWedgeSign, ← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    insertWedgeSign (insertWedgeIndex J v hv) i *
          insertWedgeSign (insertWedgeIndex J i hi) v =
        insertWedgeSign (insertWedgeIndex J v hv) i *
          insertWedgeSign (insertWedgeIndex J i hi) v *
            (insertWedgeSign J i * insertWedgeSign J i) := by
              rw [hleft, mul_one]
    _ = insertWedgeSign (insertWedgeIndex J v hv) i *
          insertWedgeSign J i *
            (insertWedgeSign J i *
              insertWedgeSign (insertWedgeIndex J i hi) v) := by
              ring
    _ = insertWedgeSign (insertWedgeIndex J v hv) i *
          insertWedgeSign J i *
            (-(insertWedgeSign J v *
              insertWedgeSign (insertWedgeIndex J v hv) i)) := by
              rw [hswap]
    _ = -(insertWedgeSign J v * insertWedgeSign J i) *
          (insertWedgeSign (insertWedgeIndex J v hv) i *
            insertWedgeSign (insertWedgeIndex J v hv) i) := by
              ring
    _ = -(insertWedgeSign J v * insertWedgeSign J i) := by
              rw [hright, mul_one]

omit [Fintype V] in
lemma eraseWedgeIndex_insert_other {p : ℕ}
    (J : Set.powersetCard V (p + 1)) (i v : V)
    (hi : i ∉ (J : Finset V)) (hv : v ∈ (J : Finset V)) :
    eraseWedgeIndex (insertWedgeIndex J i hi) v (by
        simp [insertWedgeIndex, hv]) =
      insertWedgeIndex (eraseWedgeIndex J v hv) i (by
        simp [eraseWedgeIndex, hi]) := by
  have hiv : i ≠ v := by
    intro h
    subst i
    exact hi hv
  apply Subtype.ext
  ext w
  simp [insertWedgeIndex, eraseWedgeIndex]
  constructor
  · rintro ⟨hwv, hwi | hwJ⟩
    · exact Or.inl hwi
    · exact Or.inr ⟨hwv, hwJ⟩
  · rintro (hwi | ⟨hwv, hwJ⟩)
    · refine ⟨?_, Or.inl hwi⟩
      intro hwv
      exact hiv (hwi.symm.trans hwv)
    · exact ⟨hwv, Or.inr hwJ⟩

omit [Fintype V] in
lemma eraseWedgeIndex_insert_self {p : ℕ}
    (J : Set.powersetCard V p) (i : V)
    (hi : i ∉ (J : Finset V)) :
    eraseWedgeIndex (insertWedgeIndex J i hi) i (by
      simp [insertWedgeIndex]) = J := by
  apply Subtype.ext
  ext w
  simp [insertWedgeIndex, eraseWedgeIndex, hi]

/- Removing a vertex from a target monomial exactly compensates for
inserting that vertex into the exterior index. -/
omit [Fintype V] in
lemma rawKoszulMultidegree_erase_insert
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (J : Set.powersetCard V p) (i : V)
    (hi : i ∉ (J : Finset V))
    (t : FaceMonomial K (r + 1)) (hit : i ∈ t.1) :
    rawKoszulMultidegree J t =
      rawKoszulMultidegree
        (insertWedgeIndex J i hi)
        (eraseFaceMonomial K t i hit) := by
  let m : FaceMonomial K r := eraseFaceMonomial K t i hit
  have htface : monomialSupport t.1 ∈ K.faces :=
    t.2.resolve_left (by omega)
  have hconsSym : i ::ₛ m.1 = t.1 := by
    exact Sym.cons_erase hit
  have hsupp :
      insert i (monomialSupport m.1) =
        monomialSupport t.1 := by
    rw [← hconsSym, monomialSupport_cons]
  have hface :
      insert i (monomialSupport m.1) ∈ K.faces := by
    rw [hsupp]
    exact htface
  have hcons : consMonomial i m hface = t := by
    apply Subtype.ext
    exact hconsSym
  calc
    rawKoszulMultidegree J t =
        rawKoszulMultidegree J (consMonomial i m hface) := by
          rw [hcons]
    _ = rawKoszulMultidegree (insertWedgeIndex J i hi) m :=
      rawKoszulMultidegree_cons_eraseWedge J i hi m hface
    _ = rawKoszulMultidegree
        (insertWedgeIndex J i hi)
        (eraseFaceMonomial K t i hit) := rfl

/- Coordinate multiplication commutes with projection to a raw
multidegree component. -/
omit [Fintype V] in
lemma rawProjection_mulVertex
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (J : Set.powersetCard V p)
    (i : V) (hi : i ∉ (J : Finset V))
    (α : Multiset V) (x : Piece K r)
    (t : FaceMonomial K (r + 1)) :
    (if rawKoszulMultidegree J t = α then
        mulVertex K i r x t
      else 0) =
      mulVertex K i r
        ((x.filter fun m =>
          rawKoszulMultidegree
            (insertWedgeIndex J i hi) m = α)) t := by
  rw [mulVertex_apply, mulVertex_apply]
  by_cases hit : i ∈ t.1
  · rw [dif_pos hit, dif_pos hit]
    have hdegree :=
      rawKoszulMultidegree_erase_insert K J i hi t hit
    rw [Finsupp.filter_apply]
    by_cases hα : rawKoszulMultidegree J t = α
    · rw [if_pos hα, if_pos (hdegree ▸ hα)]
    · rw [if_neg hα, if_neg (fun h => hα (hdegree.trans h))]
  · rw [dif_neg hit, dif_neg hit]
    split_ifs <;> rfl

/-- The coordinate Koszul differential preserves every raw multidegree. -/
lemma rawKoszulMultidegreeProjection_boundary
    (K : PreAbstractSimplicialComplex V)
    (r p : ℕ) (α : Multiset V)
    (x : BigradedKoszulTerm (ι := V) K r (p + 1)) :
    rawKoszulMultidegreeProjection K (r + 1) p α
        (bigradedKoszulBoundary K coordinateCoefficients r p x) =
      bigradedKoszulBoundary K coordinateCoefficients r p
        (rawKoszulMultidegreeProjection K r (p + 1) α x) := by
  funext J
  ext t
  rw [rawKoszulMultidegreeProjection_apply,
    bigradedKoszulBoundary_apply,
    bigradedKoszulBoundary_apply]
  have hcoeff (g : V → Piece K (r + 1)) :
      ((∑ i, g i) : Piece K (r + 1)) t = ∑ i, g i t := by
    simpa only [Finset.sum_apply] using
      congrFun (Finsupp.coe_finsetSum Finset.univ g) t
  rw [hcoeff, hcoeff]
  simp only [mulLinear_coordinateCoefficients]
  by_cases hα : rawKoszulMultidegree J t = α
  · rw [if_pos hα]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases hi : i ∉ (J : Finset V)
    · simp only [dif_pos hi, Finsupp.smul_apply]
      have hproj := rawProjection_mulVertex K J i hi α
        (x (insertWedgeIndex J i hi)) t
      rw [if_pos hα] at hproj
      apply congrArg (fun z : ℚ => insertWedgeSign J i • z)
      change
        ((mulVertex K i r) (x (insertWedgeIndex J i hi))) t =
          ((mulVertex K i r)
            ((x (insertWedgeIndex J i hi)).filter fun m =>
              rawKoszulMultidegree (insertWedgeIndex J i hi) m = α)) t
      exact hproj
    · simp only [dif_neg hi, Finsupp.zero_apply]
  · rw [if_neg hα]
    symm
    apply Finset.sum_eq_zero
    intro i _hi
    by_cases hi : i ∉ (J : Finset V)
    · simp only [dif_pos hi, Finsupp.smul_apply]
      have hzero :=
        rawProjection_mulVertex K J i hi α
          (x (insertWedgeIndex J i hi)) t
      rw [if_neg hα] at hzero
      have hprojzero :
          ((mulVertex K i r)
              ((rawKoszulMultidegreeProjection K r (p + 1) α) x
                (insertWedgeIndex J i hi))) t = 0 := by
        change
          ((mulVertex K i r)
            ((x (insertWedgeIndex J i hi)).filter fun m =>
              rawKoszulMultidegree (insertWedgeIndex J i hi) m = α)) t = 0
        exact hzero.symm
      rw [hprojzero, smul_zero]
    · simp only [dif_neg hi, Finsupp.zero_apply]

omit [Fintype V] [LinearOrder V] in
lemma rawKoszulMultidegreeProjection_idem
    (K : PreAbstractSimplicialComplex V)
    (r p : ℕ) (α : Multiset V)
    (x : BigradedKoszulTerm (ι := V) K r p) :
    rawKoszulMultidegreeProjection K r p α
        (rawKoszulMultidegreeProjection K r p α x) =
      rawKoszulMultidegreeProjection K r p α x := by
  funext I
  ext m
  simp only [rawKoszulMultidegreeProjection_apply]
  split_ifs <;> rfl

/-- The actual linear subspace carried by one raw multidegree. -/
def RawKoszulMultidegreeComponent
    (K : PreAbstractSimplicialComplex V)
    (r p : ℕ) (α : Multiset V) :
    Submodule ℚ (BigradedKoszulTerm (ι := V) K r p) :=
  LinearMap.range (rawKoszulMultidegreeProjection K r p α)

omit [Fintype V] [LinearOrder V] in
lemma mem_rawKoszulMultidegreeComponent_iff
    (K : PreAbstractSimplicialComplex V)
    (r p : ℕ) (α : Multiset V)
    (x : BigradedKoszulTerm (ι := V) K r p) :
    x ∈ RawKoszulMultidegreeComponent K r p α ↔
      rawKoszulMultidegreeProjection K r p α x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact rawKoszulMultidegreeProjection_idem K r p α y
  · intro hx
    exact ⟨x, hx⟩

/-- The coordinate Koszul boundary restricted to one raw multidegree. -/
noncomputable def rawKoszulMultidegreeComponentBoundary
    (K : PreAbstractSimplicialComplex V)
    (r p : ℕ) (α : Multiset V) :
    RawKoszulMultidegreeComponent K r (p + 1) α →ₗ[ℚ]
      RawKoszulMultidegreeComponent K (r + 1) p α where
  toFun x :=
    ⟨bigradedKoszulBoundary K coordinateCoefficients r p x.1,
      (mem_rawKoszulMultidegreeComponent_iff K (r + 1) p α _).2 (by
        rw [rawKoszulMultidegreeProjection_boundary]
        rw [(mem_rawKoszulMultidegreeComponent_iff
          K r (p + 1) α x.1).mp x.2])⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    exact map_smul _ _ _

/-! ### Repeated multidegrees -/

omit [Fintype V] [LinearOrder V] in
lemma mem_monomial_of_repeated_rawMultidegree
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V) (v : V)
    (hvα : 2 ≤ α.count v)
    (I : Set.powersetCard V (p + 1))
    (m : FaceMonomial K r)
    (hvI : v ∈ (I : Finset V))
    (htotal : rawKoszulMultidegree I m = α) :
    v ∈ m.1 := by
  have hcount := congrArg (Multiset.count v) htotal
  simp only [rawKoszulMultidegree, Multiset.count_add] at hcount
  have hIcount : (I : Finset V).1.count v = 1 := by
    exact Multiset.count_eq_one_of_mem (I : Finset V).2 hvI
  rw [hIcount] at hcount
  by_contra hvm
  have hmcount : (m.1 : Multiset V).count v = 0 :=
    Multiset.count_eq_zero.mpr hvm
  rw [hmcount] at hcount
  omega

omit [Fintype V] [LinearOrder V] in
lemma mem_monomial_of_repeated_rawMultidegree_not_wedge
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V) (v : V)
    (hvα : 2 ≤ α.count v)
    (I : Set.powersetCard V p)
    (m : FaceMonomial K r)
    (hvI : v ∉ (I : Finset V))
    (htotal : rawKoszulMultidegree I m = α) :
    v ∈ m.1 := by
  have hcount := congrArg (Multiset.count v) htotal
  simp only [rawKoszulMultidegree, Multiset.count_add] at hcount
  have hIcount : (I : Finset V).1.count v = 0 := by
    exact Multiset.count_eq_zero.mpr (by simpa using hvI)
  rw [hIcount, zero_add] at hcount
  by_contra hvm
  have hmcount : (m.1 : Multiset V).count v = 0 :=
    Multiset.count_eq_zero.mpr hvm
  rw [hmcount] at hcount
  omega

/-- In a repeated multidegree, moving a repeated vertex back from the ring
monomial to the exterior index keeps the ring support a face. -/
def repeatedConsMonomial
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V) (v : V)
    (hvα : 2 ≤ α.count v)
    (I : Set.powersetCard V (p + 1))
    (m : FaceMonomial K r)
    (hvI : v ∈ (I : Finset V))
    (htotal : rawKoszulMultidegree I m = α) :
    FaceMonomial K (r + 1) := by
  have hvm :
      v ∈ m.1 :=
    mem_monomial_of_repeated_rawMultidegree
      α v hvα I m hvI htotal
  have hr : r ≠ 0 := by
    intro hr
    subst r
    have hempty : (m.1 : Multiset V) = 0 :=
      Multiset.card_eq_zero.mp m.1.property
    have : v ∈ (0 : Multiset V) := hempty ▸ hvm
    simp at this
  have hmface : monomialSupport m.1 ∈ K.faces :=
    m.2.resolve_left hr
  exact consMonomial v m (by
    simpa [Finset.insert_eq_of_mem,
      mem_monomialSupport.mpr hvm] using hmface)

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma repeatedConsMonomial_coe
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V) (v : V)
    (hvα : 2 ≤ α.count v)
    (I : Set.powersetCard V (p + 1))
    (m : FaceMonomial K r)
    (hvI : v ∈ (I : Finset V))
    (htotal : rawKoszulMultidegree I m = α) :
    (repeatedConsMonomial α v hvα I m hvI htotal).1 =
      v ::ₛ m.1 :=
  rfl

omit [Fintype V] [LinearOrder V] in
lemma eraseFaceMonomial_repeatedConsMonomial
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V) (v : V)
    (hvα : 2 ≤ α.count v)
    (I : Set.powersetCard V (p + 1))
    (m : FaceMonomial K r)
    (hvI : v ∈ (I : Finset V))
    (htotal : rawKoszulMultidegree I m = α) :
    eraseFaceMonomial K
        (repeatedConsMonomial α v hvα I m hvI htotal)
        v (by simp) = m := by
  apply Subtype.ext
  exact Sym.erase_cons_head m.1 v

omit [Fintype V] [LinearOrder V] in
lemma repeatedConsMonomial_eraseFaceMonomial
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V) (v : V)
    (hvα : 2 ≤ α.count v)
    (I : Set.powersetCard V (p + 1))
    (t : FaceMonomial K (r + 1))
    (hvI : v ∈ (I : Finset V))
    (hvt : v ∈ t.1)
    (htotal :
      rawKoszulMultidegree I
        (eraseFaceMonomial K t v hvt) = α) :
    repeatedConsMonomial α v hvα I
        (eraseFaceMonomial K t v hvt) hvI htotal = t := by
  apply Subtype.ext
  exact Sym.cons_erase hvt

omit [Fintype V] [LinearOrder V] in
lemma eraseFaceMonomial_consMonomial_other
    {K : PreAbstractSimplicialComplex V}
    {r : ℕ} (m : FaceMonomial K (r + 1))
    (v i : V) (hiv : i ≠ v) (hi : i ∈ m.1)
    (hface : insert v (monomialSupport m.1) ∈ K.faces) :
    eraseFaceMonomial K (consMonomial v m hface) i (by
        change i ∈ v ::ₘ (m.1 : Multiset V)
        exact Multiset.mem_cons.mpr (Or.inr hi)) =
      consMonomial v (eraseFaceMonomial K m i hi) (by
        let hiCons : i ∈ (consMonomial v m hface).1 := by
          change i ∈ v ::ₘ (m.1 : Multiset V)
          exact Multiset.mem_cons.mpr (Or.inr hi)
        have htface :
            monomialSupport
                (eraseFaceMonomial K (consMonomial v m hface) i
                  hiCons).1 ∈ K.faces :=
          (eraseFaceMonomial K (consMonomial v m hface) i
              hiCons).2.resolve_left
            (by omega)
        have herase :
            (eraseFaceMonomial K (consMonomial v m hface) i
                hiCons).1 =
              v ::ₛ (eraseFaceMonomial K m i hi).1 := by
          apply Sym.ext
          exact Multiset.erase_cons_tail (m.1 : Multiset V) hiv.symm
        rw [← monomialSupport_cons, ← herase]
        exact htface) := by
  apply Subtype.ext
  apply Sym.ext
  exact Multiset.erase_cons_tail (m.1 : Multiset V) hiv.symm

omit [Fintype V] in
lemma repeatedConsMonomial_erase_other
    {K : PreAbstractSimplicialComplex V}
    {r p : ℕ} (α : Multiset V) (v : V)
    (hvα : 2 ≤ α.count v)
    (I : Set.powersetCard V (p + 1))
    (m : FaceMonomial K (r + 1))
    (hvI : v ∈ (I : Finset V))
    (htotal : rawKoszulMultidegree I m = α)
    (i : V) (hiI : i ∉ (I : Finset V)) (him : i ∈ m.1)
    (hsource :
      rawKoszulMultidegree
        (insertWedgeIndex I i hiI)
        (eraseFaceMonomial K m i him) = α) :
    repeatedConsMonomial α v hvα
        (insertWedgeIndex I i hiI)
        (eraseFaceMonomial K m i him) (by
          simp [insertWedgeIndex, hvI]) hsource =
      eraseFaceMonomial K
        (repeatedConsMonomial α v hvα I m hvI htotal)
        i (by
          change i ∈ v ::ₘ (m.1 : Multiset V)
          exact Multiset.mem_cons.mpr (Or.inr him)) := by
  apply Subtype.ext
  apply Sym.ext
  have hiv : i ≠ v := fun h => hiI (h.symm ▸ hvI)
  change
    v ::ₘ (m.1 : Multiset V).erase i =
      (v ::ₘ (m.1 : Multiset V)).erase i
  exact (Multiset.erase_cons_tail (m.1 : Multiset V) hiv.symm).symm

/-- Contract a repeated multidegree by inserting one repeated vertex into
the exterior index and erasing it from the ring monomial. -/
def repeatedKoszulHomotopy
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (v : V) (hvα : 2 ≤ α.count v)
    (r p : ℕ) :
    BigradedKoszulTerm (ι := V) K (r + 1) p →ₗ[ℚ]
      BigradedKoszulTerm (ι := V) K r (p + 1) where
  toFun x I :=
    Finsupp.equivFunOnFinite.symm fun m =>
      if hvI : v ∈ (I : Finset V) then
        if htotal : rawKoszulMultidegree I m = α then
          insertWedgeSign (eraseWedgeIndex I v hvI) v *
            x (eraseWedgeIndex I v hvI)
              (repeatedConsMonomial α v hvα I m hvI htotal)
        else 0
      else 0
  map_add' x y := by
    funext I
    ext m
    simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.add_apply,
      Finsupp.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' a x := by
    funext I
    ext m
    simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.smul_apply,
      Finsupp.smul_apply]
    split_ifs <;> simp [mul_left_comm]

@[simp]
lemma repeatedKoszulHomotopy_apply
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (v : V) (hvα : 2 ≤ α.count v)
    (r p : ℕ)
    (x : BigradedKoszulTerm (ι := V) K (r + 1) p)
    (I : Set.powersetCard V (p + 1))
    (m : FaceMonomial K r) :
    repeatedKoszulHomotopy K α v hvα r p x I m =
      if hvI : v ∈ (I : Finset V) then
        if htotal : rawKoszulMultidegree I m = α then
          insertWedgeSign (eraseWedgeIndex I v hvI) v *
            x (eraseWedgeIndex I v hvI)
              (repeatedConsMonomial α v hvα I m hvI htotal)
        else 0
      else 0 :=
  rfl

/-- The repeated-variable contraction preserves its chosen raw
multidegree. -/
noncomputable def repeatedComponentHomotopy
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (v : V) (hvα : 2 ≤ α.count v)
    (r p : ℕ) :
    RawKoszulMultidegreeComponent K (r + 1) p α →ₗ[ℚ]
      RawKoszulMultidegreeComponent K r (p + 1) α where
  toFun x :=
    ⟨repeatedKoszulHomotopy K α v hvα r p x.1,
      (mem_rawKoszulMultidegreeComponent_iff K r (p + 1) α _).2 (by
        funext I
        ext m
        simp only [rawKoszulMultidegreeProjection_apply,
          repeatedKoszulHomotopy_apply]
        split_ifs <;> rfl)⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    exact map_smul _ _ _

@[simp]
lemma repeatedComponentHomotopy_coe
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (v : V) (hvα : 2 ≤ α.count v)
    (r p : ℕ)
    (x : RawKoszulMultidegreeComponent K (r + 1) p α) :
    (repeatedComponentHomotopy K α v hvα r p x).1 =
      repeatedKoszulHomotopy K α v hvα r p x.1 :=
  rfl

end

end Submission.Helpers.FaceRing
