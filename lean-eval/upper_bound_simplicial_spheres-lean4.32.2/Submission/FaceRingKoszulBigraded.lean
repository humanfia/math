import Submission.FaceRingKoszul

namespace Submission.Helpers.FaceRing

noncomputable section

universe u

variable {V ι : Type u} [Fintype V] [LinearOrder V]
  [Fintype ι] [LinearOrder ι]

local instance : DecidableEq V := Classical.decEq V
local instance : DecidableEq ι := Classical.decEq ι

/-!
### Bigraded form of the Koszul complex

Keeping polynomial degree and exterior degree separate removes all truncated
subtractions from the componentwise argument.  The differential below maps
polynomial degree `r` and exterior degree `p + 1` to polynomial degree
`r + 1` and exterior degree `p`.
-/

abbrev BigradedKoszulTerm
    (K : PreAbstractSimplicialComplex V) (r p : ℕ) :=
  Set.powersetCard ι p → Piece K r

/-- The Koszul differential with polynomial and exterior degrees displayed
separately. -/
noncomputable def bigradedKoszulBoundary
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r p : ℕ) :
    BigradedKoszulTerm (ι := ι) K r (p + 1) →ₗ[ℚ]
      BigradedKoszulTerm (ι := ι) K (r + 1) p where
  toFun x J :=
    ∑ i, if hi : i ∉ (J : Finset ι) then
        insertWedgeSign J i •
          mulLinear K (c i) r
            (x (insertWedgeIndex J i hi))
      else 0
  map_add' x y := by
    funext J
    change
      (∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            mulLinear K (c i) r
              ((x + y) (insertWedgeIndex J i hi))
        else 0) =
      (∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            mulLinear K (c i) r
              (x (insertWedgeIndex J i hi))
        else 0) +
      ∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            mulLinear K (c i) r
              (y (insertWedgeIndex J i hi))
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
            mulLinear K (c i) r
              ((a • x) (insertWedgeIndex J i hi))
        else 0) =
      a •
        ∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            mulLinear K (c i) r
              (x (insertWedgeIndex J i hi))
        else 0
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases hi : i ∉ (J : Finset ι)
    · simp only [dif_pos hi, Pi.smul_apply, map_smul, smul_smul]
      rw [mul_comm (insertWedgeSign J i) a]
    · simp only [dif_neg hi, smul_zero]

omit [LinearOrder V] in
lemma bigradedKoszulBoundary_apply
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 1))
    (J : Set.powersetCard ι p) :
    bigradedKoszulBoundary K c r p x J =
      ∑ i, if hi : i ∉ (J : Finset ι) then
          insertWedgeSign J i •
            mulLinear K (c i) r
              (x (insertWedgeIndex J i hi))
        else 0 :=
  rfl

section Multidegree

variable {K : PreAbstractSimplicialComplex V}

/-- The underlying multiset of a combined multidegree.  Using the raw
multiset makes the preservation statements independent of reassociation of
the two numeric gradings. -/
def rawKoszulMultidegree
    {r p : ℕ} (I : Set.powersetCard V p)
    (m : FaceMonomial K r) : Multiset V :=
  (I : Finset V).1 + (m.1 : Multiset V)

omit [Fintype V] [LinearOrder V] in
lemma rawKoszulMultidegree_card
    {r p : ℕ} (I : Set.powersetCard V p)
    (m : FaceMonomial K r) :
    (rawKoszulMultidegree I m).card = p + r := by
  have hI : ((I : Finset V).1 : Multiset V).card = p := I.2
  have hm : (m.1 : Multiset V).card = r := m.1.property
  simp only [rawKoszulMultidegree, Multiset.card_add, hI, hm]

omit [Fintype V] in
lemma rawKoszulMultidegree_cons_eraseWedge
    {r p : ℕ} (J : Set.powersetCard V p) (i : V)
    (hi : i ∉ (J : Finset V))
    (m : FaceMonomial K r)
    (hface : insert i (monomialSupport m.1) ∈ K.faces) :
    rawKoszulMultidegree J
        (consMonomial i m hface) =
      rawKoszulMultidegree (insertWedgeIndex J i hi) m := by
  simp only [rawKoszulMultidegree, consMonomial]
  have hval :
      (insertWedgeIndex J i hi : Finset V).1 =
        i ::ₘ (J : Finset V).1 := by
    letI : DecidableEq V := LinearOrder.toDecidableEq
    exact Finset.insert_val_of_notMem hi
  change
    (J : Finset V).1 + (i ::ₘ (m.1 : Multiset V)) =
      (insertWedgeIndex J i hi : Finset V).1 +
        (m.1 : Multiset V)
  rw [hval]
  exact (Multiset.add_cons i _ _).trans
    (Multiset.cons_add i _ _).symm

/-- Raw-multidegree projection. -/
def rawKoszulMultidegreeProjection
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (α : Multiset V) :
    BigradedKoszulTerm (ι := V) K r p →ₗ[ℚ]
      BigradedKoszulTerm (ι := V) K r p where
  toFun x I :=
    (x I).filter (fun m => rawKoszulMultidegree I m = α)
  map_add' x y := by
    funext I
    exact Finsupp.filter_add
  map_smul' a x := by
    funext I
    ext m
    simp only [Finsupp.filter_apply, Pi.smul_apply,
      Finsupp.smul_apply]
    split_ifs <;> simp

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma rawKoszulMultidegreeProjection_apply
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (α : Multiset V)
    (x : BigradedKoszulTerm (ι := V) K r p)
    (I : Set.powersetCard V p) (m : FaceMonomial K r) :
    rawKoszulMultidegreeProjection K r p α x I m =
      if rawKoszulMultidegree I m = α then x I m else 0 :=
  rfl

omit [LinearOrder V] in
lemma sum_rawKoszulMultidegreeProjection
    (K : PreAbstractSimplicialComplex V) (r p : ℕ)
    (x : BigradedKoszulTerm (ι := V) K r p) :
    (∑ α : Sym V (p + r),
        rawKoszulMultidegreeProjection K r p
          (α : Multiset V) x) = x := by
  funext I
  ext m
  rw [Finset.sum_apply]
  let g := fun β : Sym V (p + r) =>
    (rawKoszulMultidegreeProjection K r p
      (β : Multiset V) x I)
  have hcoeff :
      ((∑ β, g β) : Piece K r) m =
        ∑ β, g β m := by
    simpa only [Finset.sum_apply] using
      congrFun (Finsupp.coe_finsetSum Finset.univ g) m
  rw [hcoeff]
  have hcard :
      (rawKoszulMultidegree I m).card = p + r :=
    rawKoszulMultidegree_card I m
  let α : Sym V (p + r) :=
    ⟨rawKoszulMultidegree I m, hcard⟩
  rw [Finset.sum_eq_single α]
  · simp only [g, rawKoszulMultidegreeProjection_apply]
    have hraw :
        rawKoszulMultidegree I m = (α : Multiset V) := by
      rfl
    rw [if_pos hraw]
  · intro β _hβ hβα
    simp only [g, rawKoszulMultidegreeProjection_apply]
    rw [if_neg]
    intro h
    apply hβα
    apply Sym.ext
    exact h.symm
  · simp

end Multidegree

/-! ### The differential squares to zero -/

/-- Ordered pairs of distinct parameter rows outside a fixed wedge. -/
def KoszulStepPair {p : ℕ} (J : Set.powersetCard ι p) :=
  {z : ι × ι //
    z.1 ∉ (J : Finset ι) ∧
      z.2 ∉ (J : Finset ι) ∧ z.1 ≠ z.2}

def koszulStepPairSwap {p : ℕ}
    (J : Set.powersetCard ι p) :
    KoszulStepPair J → KoszulStepPair J :=
  fun z => ⟨(z.1.2, z.1.1), z.2.2.1, z.2.1, z.2.2.2.symm⟩

noncomputable instance {p : ℕ} (J : Set.powersetCard ι p) :
    Fintype (KoszulStepPair J) := by
  classical
  unfold KoszulStepPair
  infer_instance

omit [Fintype ι] in
private lemma not_mem_insertWedgeIndex'
    {p : ℕ} (J : Set.powersetCard ι p) (i j : ι)
    (hi : i ∉ (J : Finset ι)) (hj : j ∉ (J : Finset ι))
    (hji : j ≠ i) :
    j ∉ (insertWedgeIndex J i hi : Finset ι) := by
  simpa only [insertWedgeIndex, Finset.mem_insert, not_or] using
    And.intro hji hj

/-- One ordered-pair summand in a double Koszul differential. -/
def koszulStepPairTerm
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r : ℕ) {p : ℕ} (J : Set.powersetCard ι p)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 2))
    (z : KoszulStepPair J) : Piece K (r + 2) :=
  insertWedgeSign J z.1.1 •
    mulLinear K (c z.1.1) (r + 1)
      (insertWedgeSign
          (insertWedgeIndex J z.1.1 z.2.1) z.1.2 •
        mulLinear K (c z.1.2) r
          (x
            (insertWedgeIndex
              (insertWedgeIndex J z.1.1 z.2.1)
              z.1.2
              (not_mem_insertWedgeIndex' J z.1.1 z.1.2
                z.2.1 z.2.2.1 z.2.2.2.symm))))

omit [LinearOrder V] [Fintype ι] in
lemma koszulStepPairTerm_swap_add
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r : ℕ) {p : ℕ} (J : Set.powersetCard ι p)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 2))
    (z : KoszulStepPair J) :
    koszulStepPairTerm K c r J x z +
        koszulStepPairTerm K c r J x (koszulStepPairSwap J z) = 0 := by
  rcases z with ⟨⟨i, j⟩, hi, hj, hij⟩
  have hindex :=
    insertWedgeIndex_comm J i j hi hj hij
  have hsign :=
    insertWedgeSign_swap J i j hi hj hij
  have hmul :
      mulLinear K (c i) (r + 1)
          (mulLinear K (c j) r
            (x
              (insertWedgeIndex
                (insertWedgeIndex J i hi) j
                (not_mem_insertWedgeIndex' J i j hi hj hij.symm)))) =
        mulLinear K (c j) (r + 1)
          (mulLinear K (c i) r
            (x
              (insertWedgeIndex
                (insertWedgeIndex J j hj) i
                (not_mem_insertWedgeIndex' J j i hj hi hij)))) := by
    rw [hindex]
    exact LinearMap.congr_fun (mulLinear_comm K (c i) (c j) r) _
  simp only [koszulStepPairTerm, koszulStepPairSwap,
    map_smul, smul_smul]
  rw [hmul, hsign]
  module

omit [LinearOrder V] in
lemma sum_koszulStepPairTerm_eq_zero
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r : ℕ) {p : ℕ} (J : Set.powersetCard ι p)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 2)) :
    ∑ z : KoszulStepPair J, koszulStepPairTerm K c r J x z = 0 := by
  classical
  apply Finset.sum_involution
    (s := Finset.univ)
    (f := koszulStepPairTerm K c r J x)
    (g := fun z _ => koszulStepPairSwap J z)
  · intro z _hz
    exact koszulStepPairTerm_swap_add K c r J x z
  · intro z _hz _hterm hswap
    have hpair := congrArg (fun w : KoszulStepPair J => w.1) hswap
    exact z.2.2.2 (congrArg Prod.fst hpair).symm
  · simp
  · intro z _hz
    apply Subtype.ext
    exact Prod.ext rfl rfl

omit [LinearOrder V] in
/-- Consecutive bigraded Koszul differentials compose to zero. -/
lemma bigradedKoszulBoundary_sq
    (K : PreAbstractSimplicialComplex V) (c : ι → V → ℚ)
    (r p : ℕ)
    (x : BigradedKoszulTerm (ι := ι) K r (p + 2)) :
    bigradedKoszulBoundary K c (r + 1) p
        (bigradedKoszulBoundary K c r (p + 1) x) = 0 := by
  classical
  funext J
  let f : ι → ι → Piece K (r + 2) :=
    fun i j =>
      if hi : i ∉ (J : Finset ι) then
        if hj : j ∉ (J : Finset ι) then
          if hij : i ≠ j then
            koszulStepPairTerm K c r J x
              ⟨(i, j), hi, hj, hij⟩
          else 0
        else 0
      else 0
  have hanti : ∀ i j, f i j + f j i = 0 := by
    intro i j
    by_cases hi : i ∉ (J : Finset ι)
    · by_cases hj : j ∉ (J : Finset ι)
      · by_cases hij : i ≠ j
        · have hji : j ≠ i := hij.symm
          simp only [f, dif_pos hi, dif_pos hj,
            dif_pos hij, dif_pos hji]
          have hswap :
              koszulStepPairSwap J
                  (⟨(i, j), hi, hj, hij⟩ : KoszulStepPair J) =
                (⟨(j, i), hj, hi, hji⟩ : KoszulStepPair J) := by
            rfl
          rw [← hswap]
          exact koszulStepPairTerm_swap_add K c r J x _
        · have hEq : i = j := not_ne_iff.mp hij
          subst j
          simp only [f, dif_pos hi, dif_neg (not_ne_iff.mpr rfl),
            zero_add]
      · simp only [f, dif_pos hi, dif_neg hj, add_zero]
    · by_cases hj : j ∉ (J : Finset ι)
      · simp only [f, dif_neg hi, dif_pos hj, zero_add]
      · simp only [f, dif_neg hi, dif_neg hj, add_zero]
  have hdouble :
      (∑ i, ∑ j, f i j) = 0 := by
    have hswap :
        (∑ i, ∑ j, f i j) =
          ∑ i, ∑ j, f j i :=
      Finset.sum_comm
    have hneg :
        (∑ i, ∑ j, f j i) =
          -(∑ i, ∑ j, f i j) := by
      calc
        (∑ i, ∑ j, f j i) =
            ∑ i, ∑ j, -f i j := by
          apply Finset.sum_congr rfl
          intro i _hi
          apply Finset.sum_congr rfl
          intro j _hj
          exact eq_neg_of_add_eq_zero_left (hanti j i)
        _ = -(∑ i, ∑ j, f i j) := by
          simp only [Finset.sum_neg_distrib]
    have hself :
        (∑ i, ∑ j, f i j) =
          -(∑ i, ∑ j, f i j) :=
      hswap.trans hneg
    have htwo :
        (2 : ℚ) • (∑ i, ∑ j, f i j) = 0 := by
      calc
        (2 : ℚ) • (∑ i, ∑ j, f i j) =
            (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j) := by
          exact two_smul ℚ _
        _ = (∑ i, ∑ j, f i j) +
              -(∑ i, ∑ j, f i j) := by
          exact congrArg
            (fun y => (∑ i, ∑ j, f i j) + y) hself
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hboundary :
      bigradedKoszulBoundary K c (r + 1) p
          (bigradedKoszulBoundary K c r (p + 1) x) J =
        ∑ i, ∑ j, f i j := by
    simp only [bigradedKoszulBoundary_apply, map_sum,
      apply_dite, map_zero, map_smul, Finset.smul_sum,
      smul_smul]
    simp only [f, koszulStepPairTerm, insertWedgeIndex]
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases hi : i ∉ (J : Finset ι)
    · simp only [dif_pos hi]
      apply Finset.sum_congr rfl
      intro j _hj
      by_cases hj : j ∉ (J : Finset ι)
      · simp only [dif_pos hj]
        by_cases hij : i ≠ j
        · simp only [dif_pos hij]
          split
          · simp only [map_smul, smul_smul]
          · rename_i hnot
            exfalso
            apply hnot
            simp [hj, hij.symm]
        · simp only [dif_neg hij]
          have hEq : i = j := not_ne_iff.mp hij
          subst j
          split
          · rename_i hbad
            exfalso
            exact hbad (by simp)
          · simp only [smul_zero]
      · simp only [dif_neg hj]
        have hjmem : j ∈ (J : Finset ι) := not_not.mp hj
        split
        · rename_i hbad
          exfalso
          apply hbad
          letI : DecidableEq ι := LinearOrder.toDecidableEq
          exact Finset.mem_insert_of_mem hjmem
        · simp only [smul_zero]
    · simp only [dif_neg hi, Finset.sum_const_zero]
  change
    bigradedKoszulBoundary K c (r + 1) p
        (bigradedKoszulBoundary K c r (p + 1) x) J =
      (0 : Piece K (r + 2))
  exact hboundary.trans hdouble

end

end Submission.Helpers.FaceRing
