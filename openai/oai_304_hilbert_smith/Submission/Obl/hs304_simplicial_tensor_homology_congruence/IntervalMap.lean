import Submission.Obl.hs304_simplicial_tensor_homology_congruence.Cylinder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open CategoryTheory.Preadditive CategoryTheory.Limits
open scoped Simplicial

namespace Submission.Obl.hs304_simplicial_tensor_homology_congruence

abbrev rationalAF := alternatingFaceMapComplex (ModuleCat.{0} ℚ)

/-- The cut index of an interval simplex. -/
def intervalEquiv (n : ℕ) : Fin (n + 2) ≃ Δ[1] _⦋n⦌ :=
  Equiv.ofBijective SSet.stdSimplex.objMk₁ SSet.stdSimplex.objMk₁_bijective

@[simp]
lemma intervalEquiv_apply (n : ℕ) (j : Fin (n + 2)) :
    intervalEquiv n j = SSet.stdSimplex.objMk₁ j := rfl

/-- Deleting vertex `i` deletes a zero precisely when `i` precedes the cut. -/
def intervalFace {n : ℕ} (j : Fin (n + 3)) (i : Fin (n + 2)) : Fin (n + 2) :=
  if h : j ≤ i.castSucc then
    j.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt h i.castSucc_lt_succ))
  else j.pred (Fin.ne_zero_of_lt (lt_of_not_ge h))

@[simp]
lemma intervalFace_val {n : ℕ} (j : Fin (n + 3)) (i : Fin (n + 2)) :
    (intervalFace j i).val = if j.val ≤ i.val then j.val else j.val - 1 := by
  by_cases h : j ≤ i.castSucc
  · have hv : j.val ≤ i.val := h
    simp [intervalFace, h, hv]
  · have hv : ¬ j.val ≤ i.val := h
    simp [intervalFace, h, hv]

lemma interval_face {n : ℕ} (j : Fin (n + 3)) (i : Fin (n + 2)) :
    (Δ[1]).δ i (SSet.stdSimplex.objMk₁ j) =
      SSet.stdSimplex.objMk₁ (intervalFace j i) := by
  unfold intervalFace
  split_ifs with h
  · exact SSet.stdSimplex.δ_objMk₁_of_le j i h
  · exact SSet.stdSimplex.δ_objMk₁_of_lt j i (lt_of_not_ge h)

variable {X Y : SimplicialObject (ModuleCat.{0} ℚ)} {f g : X ⟶ Y}
variable (H : Homotopy (rationalAF.map f) (rationalAF.map g))

@[simp]
lemma fin_two_val (n : ℕ) : (2 : Fin (n + 3)).val = 2 := by
  change 2 % (n + 3) = 2
  exact Nat.mod_eq_of_lt (by omega)

/-- A chain homotopy component viewed in the simplicial degrees. -/
abbrev homotopyComponent (n : ℕ) : X _⦋n⦌ ⟶ Y _⦋n + 1⦌ :=
  H.hom n (n + 1)

/-- The interval Alexander--Whitney formula on each copy of `Xₙ`.
Only the first nonconstant interval edge contributes a homotopy term. -/
def intervalTerm (n : ℕ) : Fin (n + 2) → (X _⦋n⦌ ⟶ Y _⦋n⦌) :=
  match n with
  | 0 => fun j => if j.val = 0 then g.app _ else f.app _
  | n + 1 => fun j => if j.val = 0 then g.app _ else
      if j.val = 1 then f.app _ - X.δ 0 ≫ homotopyComponent H n else f.app _

@[simp]
lemma intervalTerm_zero (n : ℕ) : intervalTerm H n 0 = g.app _ := by
  cases n <;> simp [intervalTerm]

lemma intervalTerm_one_zero : intervalTerm H 0 1 = f.app _ := by
  simp [intervalTerm]

lemma intervalTerm_one_succ (n : ℕ) :
    intervalTerm H (n + 1) 1 = f.app _ - X.δ 0 ≫ homotopyComponent H n := by
  simp [intervalTerm]

lemma intervalTerm_of_two_le (n : ℕ) (j : Fin (n + 2)) (hj : 2 ≤ j.val) :
    intervalTerm H n j = f.app _ := by
  cases n <;> simp [intervalTerm, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]

lemma intervalTerm_face_zero (n : ℕ) (i : Fin (n + 2)) :
    intervalTerm H n (intervalFace (0 : Fin (n + 3)) i) = g.app _ := by
  have heq : intervalFace (0 : Fin (n + 3)) i = 0 := by
    apply Fin.ext
    simp
  rw [heq, intervalTerm_zero]

lemma intervalTerm_face_one (n : ℕ) (i : Fin (n + 2)) :
    intervalTerm H n (intervalFace (1 : Fin (n + 3)) i) =
      if i.val = 0 then g.app _ else intervalTerm H n 1 := by
  by_cases hi : i.val = 0
  · have heq : intervalFace (1 : Fin (n + 3)) i = 0 := by
      apply Fin.ext
      simp [hi]
    simp [heq, hi]
  · have heq : intervalFace (1 : Fin (n + 3)) i = 1 := by
      apply Fin.ext
      simp [show 1 ≤ i.val by omega]
    simp [heq, hi]

lemma intervalTerm_face_two (n : ℕ) (i : Fin (n + 2)) :
    intervalTerm H n (intervalFace (2 : Fin (n + 3)) i) =
      if i.val < 2 then intervalTerm H n 1 else f.app _ := by
  by_cases hi : i.val < 2
  · have heq : intervalFace (2 : Fin (n + 3)) i = 1 := by
      apply Fin.ext
      rw [intervalFace_val, fin_two_val]
      simp [show ¬2 ≤ i.val by omega]
    simp [heq, hi]
  · simp only [hi, ↓reduceIte]
    apply intervalTerm_of_two_le
    rw [intervalFace_val, fin_two_val]
    simp [show 2 ≤ i.val by omega]

lemma intervalTerm_face_large (n : ℕ) (j : Fin (n + 3)) (hj : 3 ≤ j.val)
    (i : Fin (n + 2)) :
    intervalTerm H n (intervalFace j i) = f.app _ := by
  apply intervalTerm_of_two_le
  rw [intervalFace_val]
  split_ifs <;> omega

/-- The zeroth face and the alternating differential satisfy this elementary identity. -/
lemma zerothFace_differential (X : SimplicialObject (ModuleCat.{0} ℚ)) (n : ℕ) :
    AlternatingFaceMapComplex.objD X (n + 1) ≫ X.δ 0 +
      X.δ 0 ≫ AlternatingFaceMapComplex.objD X n = X.δ 0 ≫ X.δ 0 := by
  simp only [AlternatingFaceMapComplex.objD, sum_comp, comp_sum,
    zsmul_comp, comp_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_zsmul, Finset.sum_neg_distrib]
  have heq : ∀ i : Fin (n + 2), X.δ i.succ ≫ X.δ 0 = X.δ 0 ≫ X.δ i := by
    intro i
    simpa using X.δ_comp_δ (show (0 : Fin (n + 2)) ≤ i by simp)
  simp_rw [heq]
  abel


/-- The alternating boundary on the interval-indexed generators. -/
def intervalBoundary (n : ℕ) (j : Fin (n + 3)) : X _⦋n + 1⦌ ⟶ Y _⦋n⦌ :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
    (X.δ i ≫ intervalTerm H n (intervalFace j i))

lemma intervalBoundary_zero (n : ℕ) :
    intervalBoundary H n 0 = AlternatingFaceMapComplex.objD X n ≫ g.app _ := by
  simp [intervalBoundary, intervalTerm_face_zero, AlternatingFaceMapComplex.objD,
    sum_comp]

lemma intervalBoundary_large (n : ℕ) (j : Fin (n + 3)) (hj : 3 ≤ j.val) :
    intervalBoundary H n j = AlternatingFaceMapComplex.objD X n ≫ f.app _ := by
  simp [intervalBoundary, intervalTerm_face_large H n j hj,
    AlternatingFaceMapComplex.objD, sum_comp]

lemma intervalBoundary_one (n : ℕ) :
    intervalBoundary H n 1 =
      AlternatingFaceMapComplex.objD X n ≫ intervalTerm H n 1 +
        X.δ 0 ≫ (g.app _ - intervalTerm H n 1) := by
  simp only [intervalBoundary, intervalTerm_face_one,
    AlternatingFaceMapComplex.objD, sum_comp, zsmul_comp, comp_sub]
  rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ,
    Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
  abel

lemma intervalBoundary_two (n : ℕ) :
    intervalBoundary H n 2 =
      AlternatingFaceMapComplex.objD X n ≫ f.app _ +
        (X.δ 0 - X.δ 1) ≫ (intervalTerm H n 1 - f.app _) := by
  simp only [intervalBoundary, intervalTerm_face_two,
    AlternatingFaceMapComplex.objD, sum_comp, zsmul_comp,
    comp_sub, sub_comp]
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, zero_add,
    show (0 : ℕ) < 2 from by decide, show (1 : ℕ) < 2 from by decide,
    ↓reduceIte, pow_one,
    neg_zsmul, one_zsmul]
  have hlarge (k : ℕ) : ¬ k + 1 + 1 < 2 := by omega
  have hfin : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := by ext; simp
  simp only [hlarge, ↓reduceIte, hfin]
  abel


/-- The interval formula commutes with alternating boundaries. -/
lemma intervalTerm_comm (n : ℕ) (j : Fin (n + 3)) :
    intervalTerm H (n + 1) j ≫ AlternatingFaceMapComplex.objD Y n =
      intervalBoundary H n j := by
  have hf : f.app (op ⦋n + 1⦌) ≫ AlternatingFaceMapComplex.objD Y n =
      AlternatingFaceMapComplex.objD X n ≫ f.app (op ⦋n⦌) :=
    by simpa only [rationalAF, alternatingFaceMapComplex_map_f,
      alternatingFaceMapComplex_obj_d] using (rationalAF.map f).comm (n + 1) n
  have hg : g.app (op ⦋n + 1⦌) ≫ AlternatingFaceMapComplex.objD Y n =
      AlternatingFaceMapComplex.objD X n ≫ g.app (op ⦋n⦌) :=
    by simpa only [rationalAF, alternatingFaceMapComplex_map_f,
      alternatingFaceMapComplex_obj_d] using (rationalAF.map g).comm (n + 1) n
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    rw [intervalTerm_zero, intervalBoundary_zero]
    exact hg
  by_cases hj1 : j.val = 1
  · have hj : j = 1 := Fin.ext (by simpa using hj1)
    subst j
    cases n with
    | zero =>
      have hh := H.comm 0
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at hh
      change f.app (op ⦋0⦌) = 0 + homotopyComponent H 0 ≫
        AlternatingFaceMapComplex.objD Y 0 + g.app (op ⦋0⦌) at hh
      simp only [zero_add] at hh
      rw [intervalTerm_one_succ, intervalBoundary_one, intervalTerm_one_zero]
      simp only [sub_comp, comp_sub, Category.assoc]
      rw [hf, hh]
      simp only [comp_add]
      abel
    | succ n =>
      have hh := H.comm (n + 1)
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hh
      simp only [rationalAF, alternatingFaceMapComplex_map_f,
        alternatingFaceMapComplex_obj_d] at hh
      change f.app (op ⦋n + 1⦌) =
        AlternatingFaceMapComplex.objD X n ≫ homotopyComponent H n +
          homotopyComponent H (n + 1) ≫ AlternatingFaceMapComplex.objD Y (n + 1) +
            g.app (op ⦋n + 1⦌) at hh
      have hh' : homotopyComponent H (n + 1) ≫ AlternatingFaceMapComplex.objD Y (n + 1) =
          f.app (op ⦋n + 1⦌) - g.app (op ⦋n + 1⦌) -
            AlternatingFaceMapComplex.objD X n ≫ homotopyComponent H n := by
        rw [hh]
        abel
      have hd : AlternatingFaceMapComplex.objD X (n + 1) ≫ X.δ 0 =
          X.δ 0 ≫ X.δ 0 - X.δ 0 ≫ AlternatingFaceMapComplex.objD X n := by
        exact (eq_sub_iff_add_eq).2 (zerothFace_differential X n)
      rw [intervalTerm_one_succ, intervalBoundary_one, intervalTerm_one_succ]
      simp only [sub_comp, comp_sub, Category.assoc]
      rw [hf, hh']
      simp only [comp_sub]
      rw [← Category.assoc (AlternatingFaceMapComplex.objD X (n + 1))
        (X.δ 0) (homotopyComponent H n), hd]
      simp only [sub_comp, Category.assoc]
      abel
  by_cases hj2 : j.val = 2
  · have hj : j = 2 := Fin.ext (by rw [fin_two_val]; exact hj2)
    subst j
    rw [intervalTerm_of_two_le H (n + 1) 2 (by rw [fin_two_val]), intervalBoundary_two]
    have hc : (X.δ 0 - X.δ 1) ≫ (intervalTerm H n 1 - f.app (op ⦋n⦌)) = 0 := by
      cases n with
      | zero => simp [intervalTerm_one_zero]
      | succ n =>
        rw [intervalTerm_one_succ]
        have heq : (f.app (op ⦋n + 1⦌) - X.δ 0 ≫ homotopyComponent H n) -
            f.app (op ⦋n + 1⦌) = -(X.δ 0 ≫ homotopyComponent H n) := by abel
        have hδ : X.δ (0 : Fin (n + 3)) ≫ X.δ (0 : Fin (n + 2)) =
            X.δ (1 : Fin (n + 3)) ≫ X.δ (0 : Fin (n + 2)) := by
          simpa using X.δ_comp_δ_self (i := (0 : Fin (n + 2)))
        rw [heq, comp_neg, ← Category.assoc, sub_comp, hδ, sub_self, zero_comp, neg_zero]
    rw [hc, add_zero]
    exact hf
  · rw [intervalTerm_of_two_le H (n + 1) j (by omega),
      intervalBoundary_large H n j (by omega)]
    exact hf

end Submission.Obl.hs304_simplicial_tensor_homology_congruence
