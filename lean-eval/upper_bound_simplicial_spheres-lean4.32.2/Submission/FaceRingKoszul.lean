import Submission.FaceRingHilbert
import Mathlib.Data.Set.PowersetCard

namespace Submission.Helpers.FaceRing

noncomputable section

universe u

variable {V ι : Type u} [Fintype V] [LinearOrder V]
  [Fintype ι] [LinearOrder ι]

/-- The homogeneous degree-`q`, homological degree-`p` term of the
degreewise Koszul complex. A coordinate is a face-ring piece indexed by a
`p`-element subset of the parameter rows. -/
abbrev KoszulTerm (K : PreAbstractSimplicialComplex V)
    (q p : ℕ) :=
  Set.powersetCard ι p → Piece K (q - p)

/- The expected dimension of a degreewise Koszul term. -/
omit [LinearOrder V] in
lemma finrank_koszulTerm
    (K : PreAbstractSimplicialComplex V) (q p : ℕ) :
    Module.finrank ℚ (KoszulTerm (ι := ι) K q p) =
      Nat.choose (Fintype.card ι) p *
        Module.finrank ℚ (Piece K (q - p)) := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change Fintype.card (Set.powersetCard ι p) *
      Module.finrank ℚ (Piece K (q - p)) =
    Nat.choose (Fintype.card ι) p *
      Module.finrank ℚ (Piece K (q - p))
  rw [show Fintype.card (Set.powersetCard ι p) =
      Nat.choose (Fintype.card ι) p by
    simpa only [Nat.card_eq_fintype_card] using
      (Set.powersetCard.card ι p)]

/-- Insert a row into a wedge index. -/
def insertWedgeIndex {p : ℕ} (J : Set.powersetCard ι p)
    (i : ι) (hi : i ∉ (J : Finset ι)) :
    Set.powersetCard ι (p + 1) :=
  ⟨insert i (J : Finset ι), by
    change (insert i (J : Finset ι)).card = p + 1
    rw [Finset.card_insert_of_notMem hi, J.2]⟩

/-- Delete a specified row from a nonempty wedge index. -/
def eraseWedgeIndex {p : ℕ} (I : Set.powersetCard ι (p + 1))
    (i : ι) (hi : i ∈ (I : Finset ι)) :
    Set.powersetCard ι p :=
  ⟨(I : Finset ι).erase i, by
    change ((I : Finset ι).erase i).card = p
    rw [Finset.card_erase_of_mem hi, I.2]
    omega⟩

omit [Fintype ι] in
@[simp]
lemma mem_eraseWedgeIndex_iff
    {p : ℕ}
    (I : Set.powersetCard ι (p + 1))
    (i j : ι) (hi : i ∈ (I : Finset ι)) :
    j ∈ (eraseWedgeIndex I i hi : Finset ι) ↔
      j ∈ (I : Finset ι) ∧ j ≠ i := by
  simp [eraseWedgeIndex, and_comm]

omit [Fintype ι] in
lemma insertWedgeIndex_eraseWedgeIndex
    {p : ℕ}
    (I : Set.powersetCard ι (p + 1))
    (i : ι) (hi : i ∈ (I : Finset ι)) :
    insertWedgeIndex (eraseWedgeIndex I i hi) i (by simp) = I := by
  apply Subtype.ext
  simp [insertWedgeIndex, eraseWedgeIndex, hi]

/-- Koszul sign for inserting `i` into the increasing wedge represented by
`J`. -/
def insertWedgeSign {p : ℕ}
    (J : Set.powersetCard ι p) (i : ι) : ℚ :=
  (-1 : ℚ) ^ ((J : Finset ι).filter (· < i)).card

omit [Fintype ι] in
private lemma not_mem_insertWedgeIndex
    {p : ℕ}
    (J : Set.powersetCard ι p) (i j : ι)
    (hi : i ∉ (J : Finset ι)) (hj : j ∉ (J : Finset ι))
    (hji : j ≠ i) :
    j ∉ (insertWedgeIndex J i hi : Finset ι) := by
  change j ∉ insert i (J : Finset ι)
  simp [hj, hji]

omit [Fintype ι] in
lemma insertWedgeSign_swap
    {p : ℕ}
    (J : Set.powersetCard ι p) (i j : ι)
    (hi : i ∉ (J : Finset ι)) (hj : j ∉ (J : Finset ι))
    (hij : i ≠ j) :
    insertWedgeSign J i *
        insertWedgeSign (insertWedgeIndex J i hi) j =
      -(insertWedgeSign J j *
        insertWedgeSign (insertWedgeIndex J j hj) i) := by
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hleft :
        (insert i (J : Finset ι)).filter (· < j) =
          insert i ((J : Finset ι).filter (· < j)) := by
      ext x
      by_cases hxi : x = i <;> simp [hxi, hij]
    have hright :
        (insert j (J : Finset ι)).filter (· < i) =
          (J : Finset ι).filter (· < i) := by
      ext x
      by_cases hxj : x = j <;>
        simp [hxj, hj, not_lt_of_ge hij.le]
    simp only [insertWedgeSign, insertWedgeIndex]
    rw [hleft, hright,
      Finset.card_insert_of_notMem (by simp [hi]), pow_succ]
    ring
  · have hleft :
        (insert i (J : Finset ι)).filter (· < j) =
          (J : Finset ι).filter (· < j) := by
      ext x
      by_cases hxi : x = i <;>
        simp [hxi, hi, not_lt_of_ge hji.le]
    have hright :
        (insert j (J : Finset ι)).filter (· < i) =
          insert j ((J : Finset ι).filter (· < i)) := by
      ext x
      by_cases hxj : x = j <;> simp [hxj, hji]
    simp only [insertWedgeSign, insertWedgeIndex]
    rw [hleft, hright,
      Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    ring

omit [Fintype ι] in
lemma insertWedgeIndex_comm
    {p : ℕ}
    (J : Set.powersetCard ι p) (i j : ι)
    (hi : i ∉ (J : Finset ι)) (hj : j ∉ (J : Finset ι))
    (hij : i ≠ j) :
    insertWedgeIndex (insertWedgeIndex J i hi) j
        (not_mem_insertWedgeIndex J i j hi hj hij.symm) =
      insertWedgeIndex (insertWedgeIndex J j hj) i
        (not_mem_insertWedgeIndex J j i hj hi hij) := by
  apply Subtype.ext
  simp [insertWedgeIndex, Finset.insert_comm]

private def pieceCastLinearMap
    (K : PreAbstractSimplicialComplex V) {a b : ℕ} (h : a = b) :
    Piece K a →ₗ[ℚ] Piece K b := by
  subst b
  exact LinearMap.id

set_option linter.unusedSectionVars false in
lemma pieceCastLinearMap_apply
    (K : PreAbstractSimplicialComplex V) {a b : ℕ} (h : a = b)
    (x : Piece K a) :
    pieceCastLinearMap K h x =
      LinearEquiv.cast (R := ℚ) (M := fun n => Piece K n) h x := by
  subst b
  rfl

private lemma cast_pieceCast_mulLinear_zero_coeff
    (K : PreAbstractSimplicialComplex V) (c : V → ℚ)
    (v : V) (hv : ({v} : Finset V) ∈ K.faces)
    (t s : ℕ) (ht : t = 0) (hs : s = 1) (hts : t + 1 = s)
    (x : Piece K t) :
    (LinearEquiv.cast (R := ℚ) (M := fun n => Piece K n) hs
        (pieceCastLinearMap K hts (mulLinear K c t x)))
        (vertexMonomial K v hv) =
      c v *
        (LinearEquiv.cast (R := ℚ) (M := fun n => Piece K n) ht x)
          (unitMonomial K) := by
  subst t
  subst s
  simpa [pieceCastLinearMap] using mulLinear_zero_coeff K c v hv x

/-- The degreewise Koszul differential. The arithmetic hypothesis ensures
that multiplication raises the polynomial degree from `q - (p + 1)` to
`q - p`. -/
noncomputable def koszulBoundary
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q p : ℕ) (hpq : p + 1 ≤ q) :
    KoszulTerm (ι := ι) K q (p + 1) →ₗ[ℚ]
      KoszulTerm (ι := ι) K q p where
  toFun x J :=
    ∑ i, if hi : i ∉ (J : Finset ι) then
        insertWedgeSign J i •
          pieceCastLinearMap K
            (show q - (p + 1) + 1 = q - p by omega)
            (mulLinear K (c i) (q - (p + 1))
              (x (insertWedgeIndex J i hi)))
      else 0
  map_add' x y := by
    funext J
    change
      (∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            (pieceCastLinearMap K
              (show q - (p + 1) + 1 = q - p by omega)
              (mulLinear K (c i) (q - (p + 1))
                ((x + y) (insertWedgeIndex J i hi))))
        else 0) =
      (∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            (pieceCastLinearMap K
              (show q - (p + 1) + 1 = q - p by omega)
              (mulLinear K (c i) (q - (p + 1))
                (x (insertWedgeIndex J i hi))))
        else 0) +
      ∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            (pieceCastLinearMap K
              (show q - (p + 1) + 1 = q - p by omega)
              (mulLinear K (c i) (q - (p + 1))
                (y (insertWedgeIndex J i hi))))
        else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases hi : i ∉ (J : Finset ι)
    · simp only [dif_pos hi, Pi.add_apply, map_add, smul_add]
    · simp only [dif_neg hi, add_zero]
  map_smul' a x := by
    funext J
    change
      (∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            (pieceCastLinearMap K
              (show q - (p + 1) + 1 = q - p by omega)
              (mulLinear K (c i) (q - (p + 1))
                ((a • x) (insertWedgeIndex J i hi))))
        else 0) =
      a •
        (∑ i, if hi : i ∉ (J : Finset ι) then
            insertWedgeSign J i •
              (pieceCastLinearMap K
                (show q - (p + 1) + 1 = q - p by omega)
                (mulLinear K (c i) (q - (p + 1))
                  (x (insertWedgeIndex J i hi))))
          else 0)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases hi : i ∉ (J : Finset ι)
    · simp only [dif_pos hi, Pi.smul_apply, map_smul, smul_smul]
      rw [mul_comm (insertWedgeSign J i) a]
    · simp only [dif_neg hi, smul_zero]

/-- If the parameter rows are normalized on active pivot vertices, the top
nonzero map in every fixed-degree Koszul complex is injective. -/
lemma koszulBoundary_succ_top_injective_normalized
    (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (hvertex : ∀ r : F, ({(r : V)} : Finset V) ∈ K.faces)
    (p : ℕ) :
    Function.Injective
      (koszulBoundary (ι := F) K (normalizedCoefficients F a)
        (p + 1) p le_rfl) := by
  intro x y hxy
  have hdiff :
      koszulBoundary (ι := F) K (normalizedCoefficients F a)
          (p + 1) p le_rfl (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  funext I
  have hZero : p + 1 - (p + 1) = 0 := Nat.sub_self _
  apply (LinearEquiv.cast
    (R := ℚ) (M := fun n => Piece K n) hZero).injective
  apply Finsupp.ext
  intro m
  rw [faceMonomial_zero_eq K m]
  have hInonempty : (I : Finset F).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI
    have hcard := I.2
    rw [hI] at hcard
    simp at hcard
  obtain ⟨r, hrI⟩ := hInonempty
  let J : Set.powersetCard F p := eraseWedgeIndex I r hrI
  have hrJ : r ∉ (J : Finset F) := by
    simp [J]
  have hIJ : insertWedgeIndex J r hrJ = I := by
    exact insertWedgeIndex_eraseWedgeIndex I r hrI
  have hcoord := congrFun hdiff J
  change _ = (0 : Piece K (p + 1 - p)) at hcoord
  have hOut : p + 1 - p = 1 := by omega
  have hcoord' := congrArg
    (LinearEquiv.cast (R := ℚ) (M := fun n => Piece K n) hOut) hcoord
  rw [map_zero] at hcoord'
  simp only [koszulBoundary, LinearMap.coe_mk, AddHom.coe_mk] at hcoord'
  rw [map_sum] at hcoord'
  have hcoeff :=
    congrArg
      (Finsupp.lapply (R := ℚ)
        (vertexMonomial K r (hvertex r))) hcoord'
  simp only [map_sum, map_zero, Finsupp.lapply_apply] at hcoeff
  rw [Finset.sum_eq_single r] at hcoeff
  · rw [dif_pos hrJ,
      map_smul, Finsupp.smul_apply,
      cast_pieceCast_mulLinear_zero_coeff K
        (normalizedCoefficients F a r) r (hvertex r)
        (p + 1 - (p + 1)) (p + 1 - p)
        hZero hOut (by omega),
      normalizedCoefficients_pivot, if_pos rfl, one_mul, hIJ] at hcoeff
    simp only [smul_eq_mul] at hcoeff
    have hzero :=
      (mul_eq_zero.mp hcoeff).resolve_left (by
        simp [insertWedgeSign])
    simpa only [Pi.sub_apply, map_sub, Finsupp.sub_apply, sub_eq_zero]
      using hzero
  · intro i _hi hi
    by_cases hiJ : i ∉ (J : Finset F)
    · rw [dif_pos hiJ,
        map_smul, Finsupp.smul_apply,
        cast_pieceCast_mulLinear_zero_coeff K
          (normalizedCoefficients F a i) r (hvertex r)
          (p + 1 - (p + 1)) (p + 1 - p)
          hZero hOut (by omega),
        normalizedCoefficients_pivot, if_neg (Ne.symm hi), zero_mul]
      simp
    · rw [dif_neg hiJ, map_zero]
      exact Finsupp.zero_apply
  · simp [hrJ]

/-- The unique exterior index in homological degree zero. -/
def zeroWedgeIndex : Set.powersetCard ι 0 :=
  ⟨∅, rfl⟩

omit [Fintype ι] [LinearOrder ι] in
lemma wedgeIndex_zero_eq (J : Set.powersetCard ι 0) :
    J = zeroWedgeIndex := by
  apply Subtype.ext
  exact Finset.card_eq_zero.mp J.2

/-- Evaluation at the empty wedge identifies the zeroth Koszul term with
the original homogeneous face-ring piece. -/
def koszulTermZeroEquiv
    (K : PreAbstractSimplicialComplex V) (q : ℕ) :
    KoszulTerm (ι := ι) K q 0 ≃ₗ[ℚ] Piece K q where
  toFun x := x zeroWedgeIndex
  invFun x := fun _ => x
  left_inv x := by
    funext J
    rw [wedgeIndex_zero_eq J]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The one-element wedge corresponding to a parameter row. -/
def singletonWedgeIndex (i : ι) : Set.powersetCard ι 1 :=
  ⟨{i}, by simp⟩

/-- The zeroth Koszul differential, expressed in the ordinary face-ring
piece. -/
def koszulBoundaryZero
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q : ℕ) (hq : 0 < q) :
    KoszulTerm (ι := ι) K q 1 →ₗ[ℚ] Piece K q :=
  (koszulTermZeroEquiv K q).toLinearMap.comp
    (koszulBoundary K c q 0 hq)

omit [LinearOrder V] in
lemma koszulBoundaryZero_apply
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q : ℕ) (hq : 0 < q)
    (x : KoszulTerm (ι := ι) K q 1) :
    koszulBoundaryZero K c q hq x =
      (Nat.sub_add_cancel hq) ▸
        ∑ i, mulLinear K (c i) (q - 1)
          (x (singletonWedgeIndex i)) := by
  cases q with
  | zero => omega
  | succ q =>
      change
        (koszulBoundary K c (q + 1) 0 hq x) zeroWedgeIndex =
          ∑ i, mulLinear K (c i) q (x (singletonWedgeIndex i))
      change
        (∑ i, if hi :
              i ∉ ((zeroWedgeIndex (ι := ι)) : Finset ι) then
            insertWedgeSign (zeroWedgeIndex (ι := ι)) i •
              pieceCastLinearMap K (by omega)
                (mulLinear K (c i) q
                  (x (insertWedgeIndex
                    (zeroWedgeIndex (ι := ι)) i hi)))
          else 0) =
        ∑ i, mulLinear K (c i) q (x (singletonWedgeIndex i))
      simp [pieceCastLinearMap, zeroWedgeIndex, insertWedgeSign,
        insertWedgeIndex, singletonWedgeIndex]

omit [LinearOrder V] in
/-- Zeroth Koszul homology is precisely reduction by the chosen linear
forms: the image of the first differential is the homogeneous relation
space. -/
lemma range_koszulBoundaryZero
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q : ℕ) (hq : 0 < q) :
    LinearMap.range (koszulBoundaryZero K c q hq) =
      (Nat.sub_add_cancel hq) ▸ linearRelations K c (q - 1) := by
  cases q with
  | zero => omega
  | succ q =>
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [koszulBoundaryZero_apply]
      apply Submodule.sum_mem
      intro i _hi
      exact mulLinear_mem_linearRelations K c q i
        (x (singletonWedgeIndex i))
    · rw [linearRelations]
      apply iSup_le
      intro i
      rintro y ⟨x, rfl⟩
      let z : KoszulTerm (ι := ι) K (q + 1) 1 :=
        fun J => if J = singletonWedgeIndex i then x else 0
      refine ⟨z, ?_⟩
      rw [koszulBoundaryZero_apply]
      simp only [z]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _hj hji
        have hne : singletonWedgeIndex j ≠ singletonWedgeIndex i := by
          intro h
          have hset := congrArg
            (fun J : Set.powersetCard ι 1 => (J : Finset ι)) h
          apply hji
          exact Finset.singleton_injective (by
            simpa [singletonWedgeIndex] using hset)
        rw [if_neg hne, map_zero]
      · simp

/-- The quotient at the end of the degreewise Koszul complex is the
positive-degree Artinian piece used by the residual-monomial presentation. -/
def koszulHomologyZeroEquiv
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q : ℕ) (hq : 0 < q) :
    (Piece K q ⧸
        (LinearMap.range (koszulBoundaryZero K c q hq) :
          Submodule ℚ (Piece K q))) ≃ₗ[ℚ]
      ArtinianPiece K c (q - 1) := by
  cases q with
  | zero => omega
  | succ q =>
      exact Submodule.quotEquivOfEq
        (LinearMap.range
          (koszulBoundaryZero K c (q + 1) (by omega)))
        (linearRelations K c q)
        (range_koszulBoundaryZero K c (q + 1) (by omega))

/-- Terms of the degree-`q` Koszul complex with the ordinary face-ring piece
in homological degree zero. -/
abbrev DegreewiseKoszulTerm
    (ι : Type u) (K : PreAbstractSimplicialComplex V)
    (q : ℕ) : ℕ → Type u
  | 0 => Piece K q
  | p + 1 => KoszulTerm (ι := ι) K q (p + 1)

noncomputable instance degreewiseKoszulTermAddCommGroup
    (K : PreAbstractSimplicialComplex V) (q p : ℕ) :
    AddCommGroup (DegreewiseKoszulTerm (ι := ι) K q p) := by
  cases p <;> infer_instance

noncomputable instance degreewiseKoszulTermModule
    (K : PreAbstractSimplicialComplex V) (q p : ℕ) :
    Module ℚ (DegreewiseKoszulTerm (ι := ι) K q p) := by
  cases p <;> infer_instance

/-- Consecutive differential in the degreewise Koszul complex. -/
noncomputable def degreewiseKoszulBoundary
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q p : ℕ) (hpq : p + 1 ≤ q) :
    DegreewiseKoszulTerm (ι := ι) K q (p + 1) →ₗ[ℚ]
      DegreewiseKoszulTerm (ι := ι) K q p := by
  cases p with
  | zero =>
      exact koszulBoundaryZero K c q (by omega)
  | succ p =>
      exact koszulBoundary K c q (p + 1) (by omega)

/-- The top-map injectivity in the version whose zeroth term is the ordinary
face-ring piece. -/
lemma degreewiseKoszulBoundary_top_injective_normalized
    (K : PreAbstractSimplicialComplex V)
    (F : Finset V) (a : F → ResidualVertex F → ℚ)
    (hvertex : ∀ r : F, ({(r : V)} : Finset V) ∈ K.faces)
    (q : ℕ) (hq : 0 < q) :
    Function.Injective
      (degreewiseKoszulBoundary (ι := F) K
        (normalizedCoefficients F a) q (q - 1) (by omega)) := by
  cases q with
  | zero => omega
  | succ p =>
      cases p with
      | zero =>
          exact (koszulTermZeroEquiv (ι := F) K 1).injective.comp
            (koszulBoundary_succ_top_injective_normalized
              K F a hvertex 0)
      | succ p =>
          exact koszulBoundary_succ_top_injective_normalized
            K F a hvertex (p + 1)

/-- Exactness in one positive internal degree, including injectivity of the
top nonzero differential. -/
def KoszulExactInDegree
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (q : ℕ) (hq : 0 < q) : Prop :=
  (∀ p, ∀ hp : p + 2 ≤ q,
      LinearMap.range
          (degreewiseKoszulBoundary K c q (p + 1) (by omega)) =
        LinearMap.ker
          (degreewiseKoszulBoundary K c q p (by omega))) ∧
    Function.Injective
      (degreewiseKoszulBoundary K c q (q - 1) (by omega))

omit [LinearOrder V] in
/-- Exactness of the positive part of one degreewise Koszul complex
identifies its zeroth homology with the corresponding iterated Hilbert
difference. -/
lemma finrank_artinianPiece_eq_iteratedDifference_of_koszulExact
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (d q : ℕ) (hd : Fintype.card ι = d)
    (hq : 0 < q) (_hqd : q ≤ d)
    (hexact : KoszulExactInDegree K c q hq) :
    (Module.finrank ℚ (ArtinianPiece K c (q - 1)) : ℤ) =
      iteratedDifference
        (fun r => (Module.finrank ℚ (Piece K r) : ℤ)) d q := by
  let C : ℕ → ℤ := fun p =>
    (Module.finrank ℚ
      (DegreewiseKoszulTerm (ι := ι) K q p) : ℤ)
  let R : ℕ → ℤ := fun p =>
    if hp : p + 1 ≤ q then
      (Module.finrank ℚ
        (LinearMap.range
          (degreewiseKoszulBoundary K c q p hp)) : ℤ)
    else 0
  let H : ℤ :=
    (Module.finrank ℚ (ArtinianPiece K c (q - 1)) : ℤ)
  have hC : ∀ p, p ≤ q →
      C p =
        (Nat.choose d p : ℤ) *
          (Module.finrank ℚ (Piece K (q - p)) : ℤ) := by
    intro p hp
    cases p with
    | zero =>
        simp [C, DegreewiseKoszulTerm]
    | succ p =>
        dsimp only [C, DegreewiseKoszulTerm]
        rw [← hd]
        exact_mod_cast finrank_koszulTerm
          (ι := ι) K q (p + 1)
  have hzero : C 0 = H + R 0 := by
    cases q with
    | zero => omega
    | succ q =>
        have hquot :=
          (linearRelations K c q).finrank_quotient_add_finrank
        dsimp only [C, H, R, DegreewiseKoszulTerm]
        rw [dif_pos (show 1 ≤ q + 1 by omega)]
        change
          (Module.finrank ℚ (Piece K (q + 1)) : ℤ) =
            (Module.finrank ℚ (ArtinianPiece K c q) : ℤ) +
              (Module.finrank ℚ
                (LinearMap.range
                  (koszulBoundaryZero K c (q + 1) (by omega))) : ℤ)
        rw [range_koszulBoundaryZero]
        convert congrArg (fun n : ℕ => (n : ℤ)) hquot.symm using 1
        simp [ArtinianPiece]
        rfl
  have hmiddle : ∀ p, p + 1 < q →
      C (p + 1) = R p + R (p + 1) := by
    intro p hp
    have hpq : p + 1 ≤ q := by omega
    have hspq : p + 1 + 1 ≤ q := by omega
    let dp :=
      degreewiseKoszulBoundary K c q p hpq
    let dnext :=
      degreewiseKoszulBoundary K c q (p + 1) hspq
    have hrank := LinearMap.finrank_range_add_finrank_ker dp
    have hker :
        LinearMap.range dnext = LinearMap.ker dp := by
      exact hexact.1 p (by omega)
    rw [← hker] at hrank
    dsimp only [C, R]
    rw [dif_pos hpq, dif_pos hspq]
    exact_mod_cast hrank.symm
  have htop : C q = R (q - 1) := by
    cases q with
    | zero => omega
    | succ q =>
        have htopq : (q + 1) - 1 + 1 ≤ q + 1 := by omega
        have hrange :=
          LinearMap.finrank_range_of_inj hexact.2
        dsimp only [C, R]
        rw [dif_pos htopq]
        exact_mod_cast hrange.symm
  have heuler :
      Arithmetic.alternatingPrefix C q = H :=
    Arithmetic.alternatingPrefix_eq_homology_of_exact
      C R H hzero hq hmiddle htop
  have hseries :
      Arithmetic.alternatingPrefix C q =
        iteratedDifference
          (fun r => (Module.finrank ℚ (Piece K r) : ℤ)) d q := by
    rw [Arithmetic.alternatingPrefix_eq_sum,
      iteratedDifference_eq_alternating_choose]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hC p (Nat.le_of_lt_succ (Finset.mem_range.mp hp))]
    ring
  exact heuler.symm.trans hseries

end

end Submission.Helpers.FaceRing
