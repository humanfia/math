import Mathlib
import Submission.Lib.HomotopyCoproducts

/-!
# Bounded above complexes from their terms, in the homotopy category

For a cochain complex `K` and `k : ℤ`, `stupidGE K k` is the brutal truncation `σ^{≥ k} K`
(the terms of `K` in degrees `≥ k`, zero below), with its inclusion `stupidGEι` into `K`,
the inclusions `stupidGEMap` between truncations and the projection `stupidGEπ` onto the
lowest term. The short complexes `σ^{≥ k+1} K ⟶ σ^{≥ k} K ⟶ K^k[-k]` and the telescope
`∐ σ ⟶ ∐ σ ⟶ K` are degreewise split, so they give distinguished triangles in the
homotopy category.

Main results, for a property `P` of `HomotopyCategory C (ComplexShape.up ℤ)` which is
closed under isomorphisms and triangulated:

* `prop_of_isStrictlyGE_of_isStrictlyLE`: if `K` is strictly supported in `[a, b]` and
  `P` contains every term of `K` as a complex in degree `0`, then `P` contains `K`;
* `prop_of_isStrictlyLE`: if moreover `P` is closed under countable coproducts and `C` has
  them, the same holds for every strictly bounded above `K`.

This is the homotopy-category analogue of the generation statements in the derived
category; it is meant for properties which do not descend along quasi-isomorphisms
(for instance the comparison of a derived functor with a degreewise one).
-/

noncomputable section

open CategoryTheory Limits ZeroObject

namespace Submission.Lib.HomotopyBoundedAbove

section Sec


variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]

/-- The terms of the brutal truncation. -/
def stupidGEX (K : CochainComplex C ℤ) (k n : ℤ) : C := if k ≤ n then K.X n else 0

/-- The identification of a surviving term of the brutal truncation (auxiliary). -/
def stupidGEXIso₀ (K : CochainComplex C ℤ) (k : ℤ) {n : ℤ} (h : k ≤ n) :
    stupidGEX K k n ≅ K.X n :=
  eqToIso (ite_eq_left h)

lemma isZero_stupidGEX (K : CochainComplex C ℤ) (k : ℤ) {n : ℤ} (h : n < k) :
    IsZero (stupidGEX K k n) := by
  rw [stupidGEX, ite_eq_right (by omega)]
  exact isZero_zero C

/-- The differentials of the brutal truncation. -/
def stupidGED (K : CochainComplex C ℤ) (k i j : ℤ) : stupidGEX K k i ⟶ stupidGEX K k j :=
  if h : k ≤ i ∧ k ≤ j then
    (stupidGEXIso₀ K k h.1).hom ≫ K.d i j ≫ (stupidGEXIso₀ K k h.2).inv else 0

lemma stupidGED_eq (K : CochainComplex C ℤ) (k : ℤ) {i j : ℤ} (hi : k ≤ i) (hj : k ≤ j) :
    stupidGED K k i j = (stupidGEXIso₀ K k hi).hom ≫ K.d i j ≫ (stupidGEXIso₀ K k hj).inv :=
  dite_eq_left (show k ≤ i ∧ k ≤ j from ⟨hi, hj⟩)

lemma stupidGED_eq_zero (K : CochainComplex C ℤ) (k : ℤ) {i j : ℤ}
    (h : ¬ (k ≤ i ∧ k ≤ j)) : stupidGED K k i j = 0 :=
  dite_eq_right h

/-- The brutal truncation `σ^{≥ k} K`: the terms of `K` in degrees `≥ k`, and zero below. -/
def stupidGE (K : CochainComplex C ℤ) (k : ℤ) : CochainComplex C ℤ where
  X n := stupidGEX K k n
  d i j := stupidGED K k i j
  shape i j hij := by
    by_cases h : k ≤ i ∧ k ≤ j
    · rw [stupidGED_eq K k h.1 h.2, K.shape i j hij, zero_comp, comp_zero]
    · exact stupidGED_eq_zero K k h
  d_comp_d' i j l _ _ := by
    by_cases hi : k ≤ i
    · by_cases hj : k ≤ j
      · by_cases hl : k ≤ l
        · rw [stupidGED_eq K k hi hj, stupidGED_eq K k hj hl]
          simp
        · rw [stupidGED_eq_zero K k (fun h => hl h.2), comp_zero]
      · rw [stupidGED_eq_zero K k (fun h => hj h.2), zero_comp]
    · rw [stupidGED_eq_zero K k (fun h => hi h.1), zero_comp]

variable (K : CochainComplex C ℤ) (k : ℤ)

/-- The identification of a surviving term of the brutal truncation. -/
def stupidGEXIso {n : ℤ} (h : k ≤ n) : (stupidGE K k).X n ≅ K.X n :=
  stupidGEXIso₀ K k h

lemma stupidGE_d_eq {i j : ℤ} (hi : k ≤ i) (hj : k ≤ j) :
    (stupidGE K k).d i j =
      (stupidGEXIso K k hi).hom ≫ K.d i j ≫ (stupidGEXIso K k hj).inv :=
  stupidGED_eq K k hi hj

lemma isZero_stupidGE_X {n : ℤ} (h : n < k) : IsZero ((stupidGE K k).X n) :=
  isZero_stupidGEX K k h

/-- The components of the inclusion `σ^{≥ k} K ⟶ K`. -/
def stupidGEιf (n : ℤ) : (stupidGE K k).X n ⟶ K.X n :=
  if h : k ≤ n then (stupidGEXIso K k h).hom else 0

lemma stupidGEιf_eq {n : ℤ} (h : k ≤ n) : stupidGEιf K k n = (stupidGEXIso K k h).hom :=
  dite_eq_left h

/-- The inclusion `σ^{≥ k} K ⟶ K`. -/
def stupidGEι : stupidGE K k ⟶ K where
  f n := stupidGEιf K k n
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    by_cases hi : k ≤ i
    · have hj : k ≤ j := by omega
      rw [stupidGEιf_eq K k hi, stupidGEιf_eq K k hj, stupidGE_d_eq K k hi hj]
      simp
    · exact (isZero_stupidGE_X K k (not_le.mp hi)).eq_of_src _ _

lemma stupidGEι_f {n : ℤ} (h : k ≤ n) :
    (stupidGEι K k).f n = (stupidGEXIso K k h).hom :=
  stupidGEιf_eq K k h

end Sec

section Sec

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
variable (K : CochainComplex C ℤ)

/-- The components of the inclusion `σ^{≥ k'} K ⟶ σ^{≥ k} K` for `k ≤ k'`. -/
def stupidGEMapf {k k' : ℤ} (h : k ≤ k') (n : ℤ) : (stupidGE K k').X n ⟶ (stupidGE K k).X n :=
  if h' : k' ≤ n then (stupidGEXIso K k' h').hom ≫ (stupidGEXIso K k (h.trans h')).inv else 0

lemma stupidGEMapf_eq {k k' : ℤ} (h : k ≤ k') {n : ℤ} (h' : k' ≤ n) :
    stupidGEMapf K h n = (stupidGEXIso K k' h').hom ≫ (stupidGEXIso K k (h.trans h')).inv :=
  dite_eq_left h'

/-- The inclusion `σ^{≥ k'} K ⟶ σ^{≥ k} K` for `k ≤ k'`. -/
def stupidGEMap {k k' : ℤ} (h : k ≤ k') : stupidGE K k' ⟶ stupidGE K k where
  f n := stupidGEMapf K h n
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    by_cases hi : k' ≤ i
    · have hj : k' ≤ j := by omega
      rw [stupidGEMapf_eq K h hi, stupidGEMapf_eq K h hj, stupidGE_d_eq K k' hi hj,
        stupidGE_d_eq K k (h.trans hi) (h.trans hj)]
      simp
    · exact (isZero_stupidGE_X K k' (not_le.mp hi)).eq_of_src _ _

lemma stupidGEMap_f {k k' : ℤ} (h : k ≤ k') {n : ℤ} (h' : k' ≤ n) :
    (stupidGEMap K h).f n = (stupidGEXIso K k' h').hom ≫ (stupidGEXIso K k (h.trans h')).inv :=
  stupidGEMapf_eq K h h'

@[reassoc (attr := simp)]
lemma stupidGEMap_ι {k k' : ℤ} (h : k ≤ k') :
    stupidGEMap K h ≫ stupidGEι K k = stupidGEι K k' := by
  ext n
  by_cases hn : k' ≤ n
  · rw [HomologicalComplex.comp_f, stupidGEMap_f K h hn, stupidGEι_f K k (h.trans hn),
      stupidGEι_f K k' hn]
    simp
  · exact (isZero_stupidGE_X K k' (not_le.mp hn)).eq_of_src _ _

@[simp]
lemma stupidGEMap_refl (k : ℤ) : stupidGEMap K (le_refl k) = 𝟙 _ := by
  ext n
  by_cases hn : k ≤ n
  · rw [stupidGEMap_f K _ hn]
    simp
  · exact (isZero_stupidGE_X K k (not_le.mp hn)).eq_of_src _ _

@[reassoc (attr := simp)]
lemma stupidGEMap_comp {k k' k'' : ℤ} (h : k ≤ k') (h' : k' ≤ k'') :
    stupidGEMap K h' ≫ stupidGEMap K h = stupidGEMap K (h.trans h') := by
  ext n
  by_cases hn : k'' ≤ n
  · rw [HomologicalComplex.comp_f, stupidGEMap_f K h' hn, stupidGEMap_f K h (h'.trans hn),
      stupidGEMap_f K (h.trans h') hn]
    simp
  · exact (isZero_stupidGE_X K k'' (not_le.mp hn)).eq_of_src _ _

/-- The projection of `σ^{≥ k} K` onto its lowest term, as a single complex in degree `k`. -/
def stupidGEπ (k : ℤ) : stupidGE K k ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) k).obj (K.X k) :=
  HomologicalComplex.mkHomToSingle (stupidGEXIso K k (le_refl k)).hom (by
    intro i hi
    have hi' : i + 1 = k := hi
    exact (isZero_stupidGE_X K k (by omega)).eq_of_src _ _)

lemma stupidGEπ_f (k : ℤ) :
    (stupidGEπ K k).f k = (stupidGEXIso K k (le_refl k)).hom ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k (K.X k)).inv := by
  simp [stupidGEπ]

end Sec

section Sec

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
variable (K : CochainComplex C ℤ)

omit [HasZeroObject C] in
lemma isZero_of_isZero_X {L : CochainComplex C ℤ} (h : ∀ n, IsZero (L.X n)) : IsZero L := by
  rw [IsZero.iff_id_eq_zero]
  ext n
  exact (h n).eq_of_src _ _

/-- The short complex `σ^{≥ k+1} K ⟶ σ^{≥ k} K ⟶ K^k[-k]`. -/
def stupidGEShortComplex (k : ℤ) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (stupidGEMap K (show k ≤ k + 1 by omega)) (stupidGEπ K k) (by
    apply HomologicalComplex.to_single_hom_ext
    exact (isZero_stupidGE_X K (k + 1) (by omega)).eq_of_src _ _)

/-- The short complex `σ^{≥ k+1} K ⟶ σ^{≥ k} K ⟶ K^k[-k]` is degreewise split. -/
def stupidGESplitting (k n : ℤ) :
    ((stupidGEShortComplex K k).map (HomologicalComplex.eval C _ n)).Splitting :=
  if hlt : n < k then
    ShortComplex.Splitting.ofIsZero _ (isZero_stupidGE_X K (k + 1) (by omega))
      (isZero_stupidGE_X K k hlt)
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by omega))
  else if heq : n = k then
    ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_stupidGE_X K (k + 1) (by omega)) (by
      subst heq
      change IsIso ((stupidGEπ K n).f n)
      rw [stupidGEπ_f]
      infer_instance)
  else
    ShortComplex.Splitting.ofIsIsoOfIsZero _ (by
      change IsIso ((stupidGEMap K (show k ≤ k + 1 by omega)).f n)
      rw [stupidGEMap_f K _ (show k + 1 ≤ n by omega)]
      infer_instance)
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ heq)

variable [HasBinaryBiproducts C]

lemma stupidGE_triangle_distinguished (k : ℤ) :
    CochainComplex.trianglehOfDegreewiseSplit (stupidGEShortComplex K k)
      (stupidGESplitting K k) ∈ distTriang _ :=
  CochainComplex.trianglehOfDegreewiseSplit_distinguished _ _

variable (P : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)))
  [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]

/-- A triangulated property containing an object in degree `0` contains its shifts to any
degree. -/
lemma prop_single (X : C) (k : ℤ) (hX : P ((HomotopyCategory.singleFunctor C 0).obj X)) :
    P ((HomotopyCategory.quotient C _).obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) k).obj X)) := by
  have h : P (((HomotopyCategory.singleFunctor C 0).obj X)⟦-k⟧) := P.le_shift (-k) _ hX
  exact P.prop_of_iso (((HomotopyCategory.singleFunctors C).shiftIso (-k) k 0
    (by omega)).app X) h

/-- The brutal truncations of a bounded above complex whose terms lie in `P` lie in `P`. -/
theorem prop_stupidGE (b : ℤ) [K.IsStrictlyLE b]
    (hK : ∀ n, P ((HomotopyCategory.singleFunctor C 0).obj (K.X n))) (m : ℕ) :
    P ((HomotopyCategory.quotient C _).obj (stupidGE K (b + 1 - m))) := by
  induction m with
  | zero =>
    apply P.prop_of_isZero
    apply Functor.map_isZero
    apply isZero_of_isZero_X
    intro n
    by_cases hn : b + 1 - ((0 : ℕ) : ℤ) ≤ n
    · exact (K.isZero_of_isStrictlyLE b n (by omega)).of_iso (stupidGEXIso K _ hn)
    · exact isZero_stupidGE_X K _ (by omega)
  | succ m ih =>
    have hk : b + 1 - ((m + 1 : ℕ) : ℤ) + 1 = b + 1 - (m : ℤ) := by push_cast; ring
    have ih' : P ((HomotopyCategory.quotient C _).obj
        (stupidGE K (b + 1 - ((m + 1 : ℕ) : ℤ) + 1))) := by
      rw [hk]; exact ih
    exact P.ext_of_isTriangulatedClosed₂ _
      (stupidGE_triangle_distinguished K (b + 1 - ((m + 1 : ℕ) : ℤ))) ih'
      (prop_single P _ _ (hK _))

omit [HasBinaryBiproducts C] in
/-- For a complex strictly concentrated in degrees `≥ a`, the brutal truncations below `a`
are isomorphic to it. -/
lemma isIso_stupidGEι (a : ℤ) [K.IsStrictlyGE a] {k : ℤ} (hk : k ≤ a) :
    IsIso (stupidGEι K k) := by
  have (n : ℤ) : IsIso ((stupidGEι K k).f n) := by
    by_cases hn : k ≤ n
    · rw [stupidGEι_f K k hn]
      infer_instance
    · exact ⟨0, (isZero_stupidGE_X K k (not_le.mp hn)).eq_of_src _ _,
        (K.isZero_of_isStrictlyGE a n (by omega)).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Finitely supported complexes from their terms, in the homotopy category.** -/
theorem prop_of_isStrictlyGE_of_isStrictlyLE (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ n, P ((HomotopyCategory.singleFunctor C 0).obj (K.X n))) :
    P ((HomotopyCategory.quotient C _).obj K) := by
  have hk : b + 1 - (((b + 1 - a).toNat : ℕ) : ℤ) ≤ a := by omega
  have := isIso_stupidGEι K a hk
  exact P.prop_of_iso ((HomotopyCategory.quotient C _).mapIso
    (asIso (stupidGEι K (b + 1 - (((b + 1 - a).toNat : ℕ) : ℤ)))))
    (prop_stupidGE K P b hK _)

end Sec

section Sec

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasCoproductsOfShape ℕ C]
variable (K : CochainComplex C ℤ) (b : ℤ)

/-- The terms of the telescope: `σ^{≥ b + 1 - m} K`. -/
abbrev telescopeTerm (m : ℕ) : CochainComplex C ℤ := stupidGE K (b + 1 - m)

/-- The coproduct of all the brutal truncations `σ^{≥ b + 1 - m} K`. -/
abbrev telescopeSum : CochainComplex C ℤ := ∐ (telescopeTerm K b)

omit [HasCoproductsOfShape ℕ C] in
lemma telescope_le (m : ℕ) : b + 1 - ((m + 1 : ℕ) : ℤ) ≤ b + 1 - (m : ℤ) := by
  push_cast; omega

/-- The shift map of the telescope. -/
def telescopeShift : telescopeSum K b ⟶ telescopeSum K b :=
  Sigma.desc (fun m => stupidGEMap K (telescope_le b m) ≫ Sigma.ι (telescopeTerm K b) (m + 1))

/-- The map from the coproduct of the truncations to `K`. -/
def telescopeDesc : telescopeSum K b ⟶ K :=
  Sigma.desc (fun m => stupidGEι K (b + 1 - m))

@[reassoc (attr := simp)]
lemma ι_telescopeShift (m : ℕ) :
    Sigma.ι (telescopeTerm K b) m ≫ telescopeShift K b =
      stupidGEMap K (telescope_le b m) ≫ Sigma.ι (telescopeTerm K b) (m + 1) := by
  simp [telescopeShift]

@[reassoc (attr := simp)]
lemma ι_telescopeDesc (m : ℕ) :
    Sigma.ι (telescopeTerm K b) m ≫ telescopeDesc K b = stupidGEι K (b + 1 - m) := by
  simp [telescopeDesc]

/-- The telescope short complex `∐ σ ⟶ ∐ σ ⟶ K`. -/
def telescopeShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (𝟙 _ - telescopeShift K b) (telescopeDesc K b) (by
    apply Sigma.hom_ext
    intro m
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, ι_telescopeDesc,
      ι_telescopeShift_assoc, ι_telescopeDesc, stupidGEMap_ι, sub_self, comp_zero])

/-- The degree `n` part of the coproduct is a coproduct. -/
def telescopeCofanIsColimit (n : ℤ) :
    IsColimit (Cofan.mk ((telescopeSum K b).X n)
      (fun m => (Sigma.ι (telescopeTerm K b) m).f n)) :=
  (Cofan.isColimitMapCoconeEquiv (HomologicalComplex.eval C _ n) _ _)
    (isColimitOfPreserves _ (colimit.isColimit _))

section Splitting

variable (n : ℤ)

/-- The first index whose truncation contains degree `n`. -/
def telescopeIndex : ℕ := (b + 1 - n).toNat

omit [HasCoproductsOfShape ℕ C] in
lemma le_iff_telescopeIndex_le (m : ℕ) : b + 1 - (m : ℤ) ≤ n ↔ telescopeIndex b n ≤ m := by
  rw [telescopeIndex, Int.toNat_le]
  omega

/-- The inclusion of `K^n` into the `j`-th summand, in degree `n`. -/
def telescopeIncl (j : ℕ) : K.X n ⟶ (telescopeSum K b).X n :=
  if h : b + 1 - (j : ℤ) ≤ n then
    (stupidGEXIso K _ h).inv ≫ (Sigma.ι (telescopeTerm K b) j).f n else 0

lemma telescopeIncl_eq {j : ℕ} (h : b + 1 - (j : ℤ) ≤ n) :
    telescopeIncl K b n j = (stupidGEXIso K _ h).inv ≫ (Sigma.ι (telescopeTerm K b) j).f n :=
  dite_eq_left h

omit [HasCoproductsOfShape ℕ C] in
lemma isZero_telescopeTerm_X {m : ℕ} (h : m < telescopeIndex b n) :
    IsZero ((telescopeTerm K b m).X n) := by
  apply isZero_stupidGE_X
  have := (le_iff_telescopeIndex_le b n m).not.mpr (by omega)
  omega

lemma ι_f_telescopeDesc_f (m : ℕ) :
    (Sigma.ι (telescopeTerm K b) m).f n ≫ (telescopeDesc K b).f n =
      (stupidGEι K (b + 1 - m)).f n := by
  rw [← HomologicalComplex.comp_f, ι_telescopeDesc]

lemma ι_f_telescopeShift_f (m : ℕ) :
    (Sigma.ι (telescopeTerm K b) m).f n ≫ (telescopeShift K b).f n =
      (stupidGEMap K (telescope_le b m)).f n ≫ (Sigma.ι (telescopeTerm K b) (m + 1)).f n := by
  rw [← HomologicalComplex.comp_f, ι_telescopeShift, HomologicalComplex.comp_f]

lemma stupidGEι_f_telescopeIncl {m : ℕ} (h : telescopeIndex b n ≤ m) :
    (stupidGEι K (b + 1 - m)).f n ≫ telescopeIncl K b n m =
      (Sigma.ι (telescopeTerm K b) m).f n := by
  have h' := (le_iff_telescopeIndex_le b n m).mpr h
  rw [telescopeIncl_eq K b n h', stupidGEι_f K _ h']
  simp

lemma telescopeIncl_telescopeDesc {j : ℕ} (h : telescopeIndex b n ≤ j) :
    telescopeIncl K b n j ≫ (telescopeDesc K b).f n = 𝟙 _ := by
  have h' := (le_iff_telescopeIndex_le b n j).mpr h
  rw [telescopeIncl_eq K b n h', Category.assoc, ι_f_telescopeDesc_f, stupidGEι_f K _ h']
  simp

lemma telescopeIncl_shift {j : ℕ} (h : telescopeIndex b n ≤ j) :
    telescopeIncl K b n j ≫ (telescopeShift K b).f n = telescopeIncl K b n (j + 1) := by
  have h' := (le_iff_telescopeIndex_le b n j).mpr h
  have h'' := (le_iff_telescopeIndex_le b n (j + 1)).mpr (by omega)
  rw [telescopeIncl_eq K b n h', telescopeIncl_eq K b n h'', Category.assoc,
    ι_f_telescopeShift_f, stupidGEMap_f K (telescope_le b j) h']
  simp

omit [HasCoproductsOfShape ℕ C] in
lemma stupidGEMap_f_stupidGEι_f (m : ℕ) :
    (stupidGEMap K (telescope_le b m)).f n ≫ (stupidGEι K (b + 1 - ((m + 1 : ℕ) : ℤ))).f n =
      (stupidGEι K (b + 1 - m)).f n := by
  rw [← HomologicalComplex.comp_f, stupidGEMap_ι]

end Splitting

end Sec

section Sec

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasCoproductsOfShape ℕ C]
variable (K : CochainComplex C ℤ) (b : ℤ) (n : ℤ)

/-- The retraction in degree `n`: on the `m`-th summand, minus the sum of the inclusions
into the summands `telescopeIndex ≤ j < m`. -/
def telescopeRetraction : (telescopeSum K b).X n ⟶ (telescopeSum K b).X n :=
  (telescopeCofanIsColimit K b n).desc (Cofan.mk _ (fun m =>
    -∑ j ∈ Finset.Ico (telescopeIndex b n) m,
      (stupidGEι K (b + 1 - m)).f n ≫ telescopeIncl K b n j))

lemma ι_f_telescopeRetraction (m : ℕ) :
    (Sigma.ι (telescopeTerm K b) m).f n ≫ telescopeRetraction K b n =
      -∑ j ∈ Finset.Ico (telescopeIndex b n) m,
        (stupidGEι K (b + 1 - m)).f n ≫ telescopeIncl K b n j :=
  (telescopeCofanIsColimit K b n).fac _ ⟨m⟩

lemma telescope_hom_ext {Y : C} {f g : (telescopeSum K b).X n ⟶ Y}
    (h : ∀ m, telescopeIndex b n ≤ m →
      (Sigma.ι (telescopeTerm K b) m).f n ≫ f = (Sigma.ι (telescopeTerm K b) m).f n ≫ g) :
    f = g := by
  apply (telescopeCofanIsColimit K b n).hom_ext
  rintro ⟨m⟩
  by_cases hm : telescopeIndex b n ≤ m
  · exact h m hm
  · exact (isZero_telescopeTerm_X K b n (not_le.mp hm)).eq_of_src _ _

lemma sum_Ico_sub_succ {M : Type*} [AddCommGroup M] (x : ℕ → M) {N m : ℕ} (h : N ≤ m) :
    ∑ j ∈ Finset.Ico N m, (x j - x (j + 1)) = x N - x m := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    abel

/-- The degreewise splitting of the telescope short complex. -/
def telescopeSplitting :
    ((telescopeShortComplex K b).map (HomologicalComplex.eval C _ n)).Splitting where
  r := telescopeRetraction K b n
  s := telescopeIncl K b n (telescopeIndex b n)
  f_r := by
    change (𝟙 _ - telescopeShift K b).f n ≫ telescopeRetraction K b n = 𝟙 _
    apply telescope_hom_ext K b n
    intro m hm
    rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, Preadditive.sub_comp,
      Category.id_comp, Preadditive.comp_sub, ← Category.assoc, ι_f_telescopeShift_f,
      Category.assoc, ι_f_telescopeRetraction, ι_f_telescopeRetraction,
      Finset.sum_Ico_succ_top hm]
    simp only [Preadditive.comp_neg, Preadditive.comp_add, Preadditive.comp_sum,
      ← Category.assoc, stupidGEMap_f_stupidGEι_f, Category.comp_id]
    rw [stupidGEι_f_telescopeIncl K b n hm]
    abel
  s_g := by
    change telescopeIncl K b n (telescopeIndex b n) ≫ (telescopeDesc K b).f n = 𝟙 _
    exact telescopeIncl_telescopeDesc K b n le_rfl
  id := by
    change telescopeRetraction K b n ≫ (𝟙 _ - telescopeShift K b).f n +
      (telescopeDesc K b).f n ≫ telescopeIncl K b n (telescopeIndex b n) = 𝟙 _
    apply telescope_hom_ext K b n
    intro m hm
    rw [Preadditive.comp_add, ← Category.assoc, ι_f_telescopeRetraction, ← Category.assoc,
      ι_f_telescopeDesc_f, Category.comp_id, HomologicalComplex.sub_f_apply,
      HomologicalComplex.id_f, Preadditive.neg_comp, Preadditive.sum_comp]
    have hterm : ∀ j ∈ Finset.Ico (telescopeIndex b n) m,
        ((stupidGEι K (b + 1 - m)).f n ≫ telescopeIncl K b n j) ≫ (𝟙 _ - (telescopeShift K b).f n) =
          (stupidGEι K (b + 1 - m)).f n ≫ telescopeIncl K b n j -
            (stupidGEι K (b + 1 - m)).f n ≫ telescopeIncl K b n (j + 1) := by
      intro j hj
      rw [Category.assoc, Preadditive.comp_sub, Category.comp_id,
        telescopeIncl_shift K b n (Finset.mem_Ico.mp hj).1, Preadditive.comp_sub]
    rw [Finset.sum_congr rfl hterm,
      sum_Ico_sub_succ (fun j => (stupidGEι K (b + 1 - m)).f n ≫ telescopeIncl K b n j) hm,
      stupidGEι_f_telescopeIncl K b n hm]
    abel

end Sec

section Sec

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasCoproductsOfShape ℕ C]
  [HasBinaryBiproducts C]
variable (K : CochainComplex C ℤ)

/-- The telescope triangle `∐ σ ⟶ ∐ σ ⟶ K ⟶ (∐ σ)[1]` is distinguished. -/
lemma telescope_triangle_distinguished (b : ℤ) :
    CochainComplex.trianglehOfDegreewiseSplit (telescopeShortComplex K b)
      (telescopeSplitting K b) ∈ distTriang _ :=
  CochainComplex.trianglehOfDegreewiseSplit_distinguished _ _

variable (P : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)))
  [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]

/-- **Bounded above complexes from their terms, in the homotopy category.**
A triangulated, isomorphism closed property of the homotopy category which is closed under
countable coproducts and contains each term of a bounded above complex (as a complex in degree
`0`) contains the complex itself. -/
theorem prop_of_isStrictlyLE (b : ℤ) [K.IsStrictlyLE b]
    (hK : ∀ n, P ((HomotopyCategory.singleFunctor C 0).obj (K.X n))) :
    P ((HomotopyCategory.quotient C _).obj K) := by
  have hsum : P ((HomotopyCategory.quotient C _).obj (telescopeSum K b)) :=
    P.prop_of_isColimit
      (Submission.Lib.HomotopyCoproducts.homotopyQuotientCoproductIsColimit (telescopeTerm K b))
      (fun m => prop_stupidGE K P b hK m.as)
  exact P.ext_of_isTriangulatedClosed₃ _ (telescope_triangle_distinguished K b) hsum hsum

end Sec

end Submission.Lib.HomotopyBoundedAbove
