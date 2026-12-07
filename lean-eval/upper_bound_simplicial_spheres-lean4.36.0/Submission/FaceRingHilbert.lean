import Submission.FaceRingRegularity
import Submission.DehnSommerville
import Submission.HomologyDomination
import Submission.Arithmetic
import Mathlib.Data.Finsupp.Multiset

namespace Submission.Helpers.FaceRing

noncomputable section

open BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]

local instance faceRingHilbertDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

open Submission.Helpers.DehnSommerville
open Submission.Helpers.DehnSommerville.FinitePolyhedron
open CarrierProto

private lemma equivNatSumOfFintype_apply_count
    {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (t : Sym α n) (a : α) :
    (Sym.equivNatSumOfFintype α n t).1 a =
      Multiset.count a (t : Multiset α) :=
  rfl

private lemma count_equivNatSumOfFintype_symm
    {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (P : {P : α → ℕ // ∑ a, P a = n}) (a : α) :
    Multiset.count a
        ((Sym.equivNatSumOfFintype α n).symm P : Multiset α) =
      P.1 a := by
  rw [← equivNatSumOfFintype_apply_count]
  exact congrArg (fun Q => Q.1 a)
    ((Sym.equivNatSumOfFintype α n).apply_symm_apply P)

/-- Homogeneous monomials with one prescribed exact support. -/
def ExactSupportSym (s : Finset V) (q : ℕ) :=
  {m : Sym V q // monomialSupport m = s}

noncomputable instance (s : Finset V) (q : ℕ) :
    Fintype (ExactSupportSym s q) := by
  letI : Fintype (Sym V q) := Sym.instFintype
  exact Fintype.subtype
    (Finset.univ.filter fun m : Sym V q => monomialSupport m = s)
    (by simp)

/-- Subtract one occurrence of every support vertex. -/
noncomputable def exactSupportExtra
    (s : Finset V) (q : ℕ) (m : ExactSupportSym s q) :
    Sym s (q - s.card) := by
  let P : s → ℕ :=
    fun v => (m.1 : Multiset V).count (v : V) - 1
  refine (Sym.equivNatSumOfFintype s (q - s.card)).symm ⟨P, ?_⟩
  have hpos : ∀ v : s, 1 ≤ (m.1 : Multiset V).count (v : V) := by
    intro v
    rw [Multiset.one_le_count_iff_mem]
    have hv : (v : V) ∈ monomialSupport m.1 := by
      rw [m.2]
      exact v.property
    simpa using (mem_monomialSupport.mp hv)
  have hsum :
      (∑ v : s, (m.1 : Multiset V).count (v : V)) = q := by
    have hm :
        (∑ v ∈ s, (m.1 : Multiset V).count v) = q := by
      rw [Multiset.sum_count_eq_card]
      · exact m.1.property
      · intro v hv
        rw [← m.2]
        exact mem_monomialSupport.mpr hv
    rw [Finset.sum_subtype s (fun _ => Iff.rfl)
      (fun v => (m.1 : Multiset V).count v)] at hm
    exact hm
  have hP : (∑ v : s, P v) =
      (∑ v : s, (m.1 : Multiset V).count (v : V)) -
        ∑ _v : s, 1 := by
    rw [Finset.sum_tsub_distrib]
    intro v _hv
    exact hpos v
  rw [hP, hsum]
  simp

/-- Add one occurrence of every prescribed support vertex. -/
noncomputable def extraToExactSupport
    (s : Finset V) (q : ℕ) (hsq : s.card ≤ q)
    (t : Sym s (q - s.card)) :
    ExactSupportSym s q := by
  let T : s → ℕ :=
    Sym.equivNatSumOfFintype s (q - s.card) t
  let P : V → ℕ :=
    fun v => if hv : v ∈ s then T ⟨v, hv⟩ + 1 else 0
  have hsum : ∑ v, P v = q := by
    have hrestrict :
        (∑ v : V, P v) = ∑ v ∈ s, P v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro v _hv hvs
      simp [P, hvs]
    rw [hrestrict, Finset.sum_subtype s (fun _ => Iff.rfl) P]
    have hP :
        (fun v : s => P (v : V)) = fun v : s => T v + 1 := by
      funext v
      simp [P, v.property]
    rw [hP]
    rw [Finset.sum_add_distrib]
    have hT : ∑ v, T v = q - s.card := by
      exact (Sym.equivNatSumOfFintype s (q - s.card) t).property
    rw [hT]
    simp [Nat.sub_add_cancel hsq]
  let m : Sym V q :=
    (Sym.equivNatSumOfFintype V q).symm ⟨P, hsum⟩
  refine ⟨m, ?_⟩
  ext v
  rw [mem_monomialSupport]
  have hcount : Multiset.count v (m : Multiset V) = P v := by
    exact count_equivNatSumOfFintype_symm q ⟨P, hsum⟩ v
  constructor
  · intro hvm
    have hp : 0 < P v := by
      rw [← hcount]
      exact Multiset.count_pos.mpr hvm
    by_contra hv
    simp [P, hv] at hp
  · intro hv
    have hp : 0 < P v := by simp [P, hv]
    have hc : 0 < Multiset.count v (m : Multiset V) := by
      exact hcount.symm ▸ hp
    exact Multiset.count_pos.mp hc

omit [LinearOrder V] in
lemma count_extraToExactSupport
    (s : Finset V) (q : ℕ) (hsq : s.card ≤ q)
    (t : Sym s (q - s.card)) (v : V) :
    Multiset.count v
        ((extraToExactSupport s q hsq t).1 : Multiset V) =
      if hv : v ∈ s then
        Multiset.count (⟨v, hv⟩ : s) (t : Multiset s) + 1
      else 0 := by
  simp only [extraToExactSupport, count_equivNatSumOfFintype_symm]
  by_cases hv : v ∈ s
  · simp only [dif_pos hv]
    rw [equivNatSumOfFintype_apply_count]
  · simp only [dif_neg hv]

omit [Fintype V] [LinearOrder V] in
lemma count_exactSupportExtra
    (s : Finset V) (q : ℕ) (m : ExactSupportSym s q) (v : s) :
    Multiset.count v (exactSupportExtra s q m : Multiset s) =
      Multiset.count (v : V) (m.1 : Multiset V) - 1 := by
  simp only [exactSupportExtra, count_equivNatSumOfFintype_symm]

omit [LinearOrder V] in
lemma exactSupportExtra_leftInverse
    (s : Finset V) (q : ℕ) (hsq : s.card ≤ q)
    (m : ExactSupportSym s q) :
    extraToExactSupport s q hsq (exactSupportExtra s q m) = m := by
  apply Subtype.ext
  apply Sym.ext
  rw [Multiset.ext]
  intro v
  by_cases hv : v ∈ s
  · have hpos : 1 ≤ (m.1 : Multiset V).count v := by
      rw [Multiset.one_le_count_iff_mem]
      have : v ∈ monomialSupport m.1 := by
        rw [m.2]
        exact hv
      simpa using (mem_monomialSupport.mp this)
    rw [count_extraToExactSupport, dif_pos hv,
      count_exactSupportExtra]
    exact Nat.sub_add_cancel hpos
  · have hzero : (m.1 : Multiset V).count v = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      apply hv
      rw [← m.2]
      exact mem_monomialSupport.mpr hmem
    rw [count_extraToExactSupport, dif_neg hv, hzero]

omit [LinearOrder V] in
lemma exactSupportExtra_rightInverse
    (s : Finset V) (q : ℕ) (hsq : s.card ≤ q)
    (t : Sym s (q - s.card)) :
    exactSupportExtra s q (extraToExactSupport s q hsq t) = t := by
  apply Sym.ext
  rw [Multiset.ext]
  intro v
  rw [count_exactSupportExtra, count_extraToExactSupport,
    dif_pos v.property]
  simp

/-- Exact-support monomials are weak compositions after removing the
mandatory first occurrence of each support vertex. -/
noncomputable def exactSupportSymEquiv
    (s : Finset V) (q : ℕ) (hsq : s.card ≤ q) :
    ExactSupportSym s q ≃ Sym s (q - s.card) where
  toFun := exactSupportExtra s q
  invFun := extraToExactSupport s q hsq
  left_inv := exactSupportExtra_leftInverse s q hsq
  right_inv := exactSupportExtra_rightInverse s q hsq

/-- A positive-degree face monomial is uniquely its face support together
with a monomial of that exact support. -/
noncomputable def faceMonomialEquivSigmaExactSupport
    (K : PreAbstractSimplicialComplex V) (q : ℕ) (hq : 0 < q) :
    FaceMonomial K q ≃
      Σ s : {s : ComplexFace K // s.1.card ≤ q},
        ExactSupportSym s.1.1 q where
  toFun m := by
    have hs : monomialSupport m.1 ∈ K.faces :=
      m.2.resolve_left (Nat.ne_of_gt hq)
    have hcard : (monomialSupport m.1).card ≤ q := by
      simpa [monomialSupport] using
        Multiset.toFinset_card_le (m.1 : Multiset V)
    exact ⟨⟨⟨monomialSupport m.1, hs⟩, hcard⟩, ⟨m.1, rfl⟩⟩
  invFun z := by
    refine ⟨z.2.1, Or.inr ?_⟩
    rw [z.2.2]
    exact z.1.1.2
  left_inv m := by
    apply Subtype.ext
    rfl
  right_inv z := by
    rcases z with ⟨⟨⟨s, hs⟩, hcard⟩, ⟨m, hm⟩⟩
    change monomialSupport m = s at hm
    subst s
    rfl

omit [LinearOrder V] in
/-- Cardinality of a positive homogeneous face-ring basis, decomposed by
exact support. -/
lemma card_faceMonomial_eq_sum_multichoose
    (K : PreAbstractSimplicialComplex V) (q : ℕ) (hq : 0 < q) :
    Fintype.card (FaceMonomial K q) =
      ∑ s : {s : ComplexFace K // s.1.card ≤ q},
        s.1.1.card.multichoose (q - s.1.1.card) := by
  rw [Fintype.card_congr (faceMonomialEquivSigmaExactSupport K q hq),
    Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _hs
  rw [Fintype.card_congr
    (exactSupportSymEquiv s.1.1 q s.2)]
  simpa using
    (Sym.card_sym_eq_multichoose (↥s.1.1) (q - s.1.1.card))

/-- The contribution to a face-ring Hilbert function from monomials with
one fixed support cardinality. -/
def supportHilbert (s q : ℕ) : ℤ :=
  if s ≤ q then (s.multichoose (q - s) : ℤ) else 0

lemma mk_supportHilbert (s : ℕ) :
    PowerSeries.mk (supportHilbert s) =
      PowerSeries.X ^ s * (PowerSeries.invOneSubPow ℤ s).val := by
  ext q
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hsq : s ≤ q
  · rw [if_pos hsq, supportHilbert, if_pos hsq,
      Arithmetic.coeff_invOneSubPow_eq_multichoose]
  · rw [if_neg hsq, supportHilbert, if_neg hsq]

/-- Multiplication of a generating series by `1 - X` takes the first
difference, with the degree-minus-one coefficient at degree zero set to
zero. -/
lemma mk_iteratedDifference_succ (P : ℕ → ℤ) (r : ℕ) :
    PowerSeries.mk (iteratedDifference P (r + 1)) =
      (1 - PowerSeries.X) *
        PowerSeries.mk (iteratedDifference P r) := by
  ext q
  cases q with
  | zero =>
      simp [iteratedDifference, sub_mul]
  | succ q =>
      simp [iteratedDifference, sub_mul]

/-- The generating series of an iterated first difference is obtained by
multiplying by the corresponding power of `1 - X`. -/
lemma mk_iteratedDifference (P : ℕ → ℤ) (r : ℕ) :
    PowerSeries.mk (iteratedDifference P r) =
      (1 - PowerSeries.X) ^ r * PowerSeries.mk P := by
  induction r with
  | zero =>
      simp [iteratedDifference]
  | succ r ih =>
      rw [mk_iteratedDifference_succ, ih, pow_succ']
      ring

lemma coeff_one_sub_X_pow_int_powerSeries (n k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℤ) ^ n) =
      (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) := by
  have hcoe :
      ((((1 - Polynomial.X : Polynomial ℤ) ^ n : Polynomial ℤ) :
          PowerSeries ℤ)) =
        (1 - PowerSeries.X : PowerSeries ℤ) ^ n := by
    simp
  rw [← hcoe, Polynomial.coeff_coe]
  exact DehnSommerville.coeff_one_sub_X_pow_int n k

/-- The coefficient form of the iterated-difference identity.  This is the
Euler characteristic used by the degreewise Koszul complex. -/
lemma iteratedDifference_eq_alternating_choose
    (P : ℕ → ℤ) (d q : ℕ) :
    iteratedDifference P d q =
      ∑ p ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ p * (Nat.choose d p : ℤ) * P (q - p) := by
  have hseries :=
    congrArg (PowerSeries.coeff q) (mk_iteratedDifference P d)
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    coeff_one_sub_X_pow_int_powerSeries,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hseries
  simpa [mul_assoc] using hseries

/-- The `d`th first difference of one exact-support contribution is the
corresponding coefficient of `X^s (1-X)^(d-s)`. -/
lemma iteratedDifference_supportHilbert
    (s d q : ℕ) (hsd : s ≤ d) :
    iteratedDifference (supportHilbert s) d q =
      if s ≤ q then
        (-1 : ℤ) ^ (q - s) * (Nat.choose (d - s) (q - s) : ℤ)
      else 0 := by
  have hseries :=
    congrArg (PowerSeries.coeff q) (mk_iteratedDifference (supportHilbert s) d)
  rw [mk_supportHilbert] at hseries
  have hproduct :
      (1 - PowerSeries.X : PowerSeries ℤ) ^ d *
          (PowerSeries.X ^ s *
            (PowerSeries.invOneSubPow ℤ s).val) =
        PowerSeries.X ^ s *
          (1 - PowerSeries.X : PowerSeries ℤ) ^ (d - s) := by
    calc
      (1 - PowerSeries.X : PowerSeries ℤ) ^ d *
          (PowerSeries.X ^ s *
            (PowerSeries.invOneSubPow ℤ s).val) =
          PowerSeries.X ^ s *
            ((1 - PowerSeries.X : PowerSeries ℤ) ^ d *
              (PowerSeries.invOneSubPow ℤ s).val) := by ring
      _ = PowerSeries.X ^ s *
          (1 - PowerSeries.X : PowerSeries ℤ) ^ (d - s) := by
        congr 1
        have hcancel :=
          PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow
            ℤ (d - s) s
        have hd : (d - s) + s = d := Nat.sub_add_cancel hsd
        rw [hd] at hcancel
        exact hcancel
  rw [hproduct, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul'] at hseries
  by_cases hsq : s ≤ q
  · rw [if_pos hsq] at hseries ⊢
    rw [coeff_one_sub_X_pow_int_powerSeries] at hseries
    exact hseries
  · rw [if_neg hsq] at hseries ⊢
    exact hseries

/-- Faces of an abstract complex together with the empty face. -/
abbrev AugmentedComplexFace (K : PreAbstractSimplicialComplex V) :=
  AugmentedAbstractFace K

/-- The support decomposition including degree zero.  The empty support is
handled as an augmented face, so this version is uniform in the degree. -/
noncomputable def faceMonomialEquivSigmaAugmentedExactSupport
    (K : PreAbstractSimplicialComplex V) (q : ℕ) :
    FaceMonomial K q ≃
      Σ s : {s : AugmentedComplexFace K // s.1.card ≤ q},
        ExactSupportSym s.1.1 q where
  toFun m := by
    have hcard : (monomialSupport m.1).card ≤ q := by
      simpa [monomialSupport] using
        Multiset.toFinset_card_le (m.1 : Multiset V)
    refine
      ⟨⟨⟨monomialSupport m.1, ?_⟩, hcard⟩, ⟨m.1, rfl⟩⟩
    rcases m.2 with hq | hface
    · left
      subst q
      have hm : m.1 = (Sym.nil : Sym V 0) :=
        Sym.eq_nil_of_card_zero m.1
      rw [hm]
      exact monomialSupport_nil
    · exact Or.inr hface
  invFun z := by
    refine ⟨z.2.1, ?_⟩
    rcases z.1.1.2 with hempty | hface
    · left
      have hsupport : monomialSupport z.2.1 = ∅ := by
        rw [z.2.2, hempty]
      have hmulti : (z.2.1 : Multiset V) = 0 := by
        rw [← Multiset.toFinset_eq_empty]
        exact hsupport
      have hcard : (z.2.1 : Multiset V).card = q :=
        z.2.1.property
      rw [hmulti] at hcard
      simpa using hcard.symm
    · right
      rw [z.2.2]
      exact hface
  left_inv m := by
    apply Subtype.ext
    rfl
  right_inv z := by
    rcases z with ⟨⟨⟨s, hs⟩, hcard⟩, ⟨m, hm⟩⟩
    change monomialSupport m = s at hm
    subst s
    rfl

omit [LinearOrder V] in
/-- Cardinality of every homogeneous face-ring basis, with the unit
included uniformly as the empty augmented support. -/
lemma card_faceMonomial_eq_sum_augmented_multichoose
    (K : PreAbstractSimplicialComplex V) (q : ℕ) :
    Fintype.card (FaceMonomial K q) =
      ∑ s : {s : AugmentedComplexFace K // s.1.card ≤ q},
        s.1.1.card.multichoose (q - s.1.1.card) := by
  rw [Fintype.card_congr
    (faceMonomialEquivSigmaAugmentedExactSupport K q),
    Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _hs
  rw [Fintype.card_congr
    (exactSupportSymEquiv s.1.1 q s.2)]
  simpa using
    (Sym.card_sym_eq_multichoose (↥s.1.1) (q - s.1.1.card))

private lemma sum_ite_eq_sum_subtype
    {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (f : A → ℤ) :
    (∑ a : A, if p a then f a else 0) =
      ∑ a : {a : A // p a}, f a := by
  classical
  calc
    (∑ a : A, if p a then f a else 0) =
        ∑ a ∈ Finset.univ.filter p, f a := by
          rw [Finset.sum_filter]
    _ = ∑ a : {a : A // p a}, f a := by
      rw [Finset.sum_subtype (p := p) (Finset.univ.filter p) (by simp) f]

omit [LinearOrder V] in
/-- The homogeneous face-ring basis is the disjoint union of its exact
supports, including the empty support in degree zero. -/
lemma card_faceMonomial_eq_sum_supportHilbert
    (K : PreAbstractSimplicialComplex V) (q : ℕ) :
    (Fintype.card (FaceMonomial K q) : ℤ) =
      ∑ s : AugmentedComplexFace K, supportHilbert s.1.card q := by
  rw [card_faceMonomial_eq_sum_augmented_multichoose]
  push_cast
  calc
    (∑ s : {s : AugmentedComplexFace K // s.1.card ≤ q},
        (s.1.1.card.multichoose (q - s.1.1.card) : ℤ)) =
        ∑ s : AugmentedComplexFace K,
          if s.1.card ≤ q then
            (s.1.card.multichoose (q - s.1.card) : ℤ)
          else 0 :=
      (sum_ite_eq_sum_subtype
        (fun s : AugmentedComplexFace K => s.1.card ≤ q)
        (fun s =>
          (s.1.card.multichoose (q - s.1.card) : ℤ))).symm
    _ = ∑ s : AugmentedComplexFace K, supportHilbert s.1.card q := by
      apply Finset.sum_congr rfl
      intro s _hs
      rfl

/-- Iterated first differences commute with a finite sum. -/
lemma iteratedDifference_fintype_sum
    {α : Type*} [Fintype α] (P : α → ℕ → ℤ) (r q : ℕ) :
    iteratedDifference (fun q => ∑ a, P a q) r q =
      ∑ a, iteratedDifference (P a) r q := by
  induction r generalizing q with
  | zero =>
      rfl
  | succ r ih =>
      cases q with
      | zero =>
          simpa [iteratedDifference] using ih 0
      | succ q =>
          simp only [iteratedDifference, ih]
          exact (Finset.sum_sub_distrib
            (s := Finset.univ)
            (f := fun a => iteratedDifference (P a) r (q + 1))
            (g := fun a => iteratedDifference (P a) r q)).symm

omit [LinearOrder V] in
/-- The iterated difference of the face-ring Hilbert function is the sum
of the corresponding exact-support differences. -/
lemma iteratedDifference_piece_eq_sum
    (K : PreAbstractSimplicialComplex V) (r q : ℕ) :
    iteratedDifference
        (fun q => (Module.finrank ℚ (Piece K q) : ℤ)) r q =
      ∑ s : AugmentedComplexFace K,
        iteratedDifference (supportHilbert s.1.card) r q := by
  have hpieces :
      (fun q => (Module.finrank ℚ (Piece K q) : ℤ)) =
        fun q => ∑ s : AugmentedComplexFace K,
          supportHilbert s.1.card q := by
    funext q
    rw [finrank_piece, card_faceMonomial_eq_sum_supportHilbert]
  rw [hpieces]
  exact iteratedDifference_fintype_sum
    (fun s : AugmentedComplexFace K => supportHilbert s.1.card) r q

end

end Submission.Helpers.FaceRing
