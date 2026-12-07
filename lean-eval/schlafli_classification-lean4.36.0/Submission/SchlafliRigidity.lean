import Submission.SchlafliLongGram
import Submission.SchlafliInvariant

noncomputable section

namespace Submission.SchlafliRigidity

open LeanEval.Geometry.SchlafliClassification
open Module
open Submission.ChamberReflections
open Submission.FlagInvariants
open Submission.PanelNormals
open Submission.SchlafliInvariant
open Submission.SchlafliLongGram
open Submission.SymmetryInvariants

/-- Equality of Schläfli symbols determines the complete normalized
panel Gram matrix. -/
theorem inner_unitPanelNormals_eq_of_schlafliSymbol_eq
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (i j : Fin d) :
    inner ℝ
        (unitPanelNormal P hP (regularDiamond P hP)
          (regularBaseFlag P hP) i)
        (unitPanelNormal P hP (regularDiamond P hP)
          (regularBaseFlag P hP) j) =
      inner ℝ
        (unitPanelNormal Q hQ (regularDiamond Q hQ)
          (regularBaseFlag Q hQ) i)
        (unitPanelNormal Q hQ (regularDiamond Q hQ)
          (regularBaseFlag Q hQ) j) := by
  by_cases hij : i = j
  · subst j
    rw [inner_unitPanelNormal_self,
      inner_unitPanelNormal_self]
  · by_cases hadj : i.val + 1 = j.val
    · let q : Fin (d - 1) := ⟨i.val, by omega⟩
      have horder :=
        congrFun hsymbol q
      have hi : leftRank q = i := by
        apply Fin.ext
        rfl
      have hj : rightRank q = j := by
        apply Fin.ext
        dsimp only [q, rightRank]
        omega
      rw [schlafliSymbol_apply, schlafliSymbol_apply,
        hi, hj] at horder
      rw [inner_unitPanelNormals_eq_neg_cos_of_adjacent
          P hP (regularDiamond P hP)
            (regularBaseFlag P hP) hadj,
        inner_unitPanelNormals_eq_neg_cos_of_adjacent
          Q hQ (regularDiamond Q hQ)
            (regularBaseFlag Q hQ) hadj,
        horder]
    · by_cases hadj' : j.val + 1 = i.val
      · rw [real_inner_comm
            (unitPanelNormal P hP (regularDiamond P hP)
              (regularBaseFlag P hP) j)
            (unitPanelNormal P hP (regularDiamond P hP)
              (regularBaseFlag P hP) i),
          real_inner_comm
            (unitPanelNormal Q hQ (regularDiamond Q hQ)
              (regularBaseFlag Q hQ) j)
            (unitPanelNormal Q hQ (regularDiamond Q hQ)
              (regularBaseFlag Q hQ) i)]
        let q : Fin (d - 1) := ⟨j.val, by omega⟩
        have horder :=
          congrFun hsymbol q
        have hj : leftRank q = j := by
          apply Fin.ext
          rfl
        have hi : rightRank q = i := by
          apply Fin.ext
          dsimp only [q, rightRank]
          omega
        rw [schlafliSymbol_apply, schlafliSymbol_apply,
          hj, hi] at horder
        rw [inner_unitPanelNormals_eq_neg_cos_of_adjacent
            P hP (regularDiamond P hP)
              (regularBaseFlag P hP) hadj',
          inner_unitPanelNormals_eq_neg_cos_of_adjacent
            Q hQ (regularDiamond Q hQ)
              (regularBaseFlag Q hQ) hadj',
          horder]
      · by_cases hilt : i.val < j.val
        · have hsep : i.val + 1 < j.val := by
            omega
          rw [inner_unitPanelNormals_eq_zero_of_separated
              P hP (regularDiamond P hP)
                (regularBaseFlag P hP) i j hsep,
            inner_unitPanelNormals_eq_zero_of_separated
              Q hQ (regularDiamond Q hQ)
                (regularBaseFlag Q hQ) i j hsep]
        · have hsep : j.val + 1 < i.val := by
            have hji : j ≠ i := Ne.symm hij
            omega
          rw [real_inner_comm
                (unitPanelNormal P hP (regularDiamond P hP)
                  (regularBaseFlag P hP) j)
                (unitPanelNormal P hP (regularDiamond P hP)
                  (regularBaseFlag P hP) i),
            real_inner_comm
                (unitPanelNormal Q hQ (regularDiamond Q hQ)
                  (regularBaseFlag Q hQ) j)
                (unitPanelNormal Q hQ (regularDiamond Q hQ)
                  (regularBaseFlag Q hQ) i),
            inner_unitPanelNormals_eq_zero_of_separated
              P hP (regularDiamond P hP)
                (regularBaseFlag P hP) j i hsep,
            inner_unitPanelNormals_eq_zero_of_separated
              Q hQ (regularDiamond Q hQ)
                (regularBaseFlag Q hQ) j i hsep]

private noncomputable def unitPanelScale {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (i : Fin d) : ℝˣ :=
  Units.mk0
    ‖panelNormal P hP (regularDiamond P hP)
      (regularBaseFlag P hP) i‖⁻¹
    (inv_ne_zero
      (norm_ne_zero_iff.mpr
        (panelNormal_ne_zero P hP (regularDiamond P hP)
          (regularBaseFlag P hP) i)))

/-- The normalized panel normals, bundled as a basis. -/
noncomputable def unitPanelBasis {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular) :
    Basis (Fin d) ℝ (E d) :=
  (panelNormalBasis P hP (regularDiamond P hP)
      (regularBaseFlag P hP)).unitsSMul
    (unitPanelScale P hP)

@[simp]
theorem unitPanelBasis_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (i : Fin d) :
    unitPanelBasis P hP i =
      unitPanelNormal P hP (regularDiamond P hP)
        (regularBaseFlag P hP) i := by
  rw [unitPanelBasis, Basis.unitsSMul_apply,
    Units.smul_def, unitPanelScale,
    panelNormalBasis_apply]
  rfl

/-- The linear equivalence carrying the normalized panel basis of one
regular polytope to that of another. -/
noncomputable def normalizedPanelLinearEquiv {d : ℕ}
    (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular) :
    E d ≃ₗ[ℝ] E d :=
  (unitPanelBasis P hP).equiv
    (unitPanelBasis Q hQ) (Equiv.refl (Fin d))

@[simp]
theorem normalizedPanelLinearEquiv_apply_unitPanelBasis
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (i : Fin d) :
    normalizedPanelLinearEquiv P Q hP hQ
        (unitPanelBasis P hP i) =
      unitPanelBasis Q hQ i := by
  rw [normalizedPanelLinearEquiv, Basis.equiv_apply]
  rfl

/-- When the symbols agree, the panel-basis equivalence preserves the
inner product. -/
theorem inner_normalizedPanelLinearEquiv
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (x y : E d) :
    inner ℝ
        (normalizedPanelLinearEquiv P Q hP hQ x)
        (normalizedPanelLinearEquiv P Q hP hQ y) =
      inner ℝ x y := by
  let B := unitPanelBasis P hP
  rw [← B.sum_repr x, ← B.sum_repr y]
  simp only [B]
  simp only [map_sum, map_smul, inner_sum, sum_inner,
    real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  rw [normalizedPanelLinearEquiv_apply_unitPanelBasis,
    normalizedPanelLinearEquiv_apply_unitPanelBasis]
  simp only [unitPanelBasis_apply]
  rw [← inner_unitPanelNormals_eq_of_schlafliSymbol_eq
      P Q hP hQ hsymbol j i]

/-- Equality of symbols therefore gives a canonical orthogonal
equivalence between the two ambient panel frames. -/
noncomputable def normalizedPanelLinearIsometryEquiv
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ) :
    E d ≃ₗᵢ[ℝ] E d where
  toLinearEquiv := normalizedPanelLinearEquiv P Q hP hQ
  norm_map' x := by
    have hinner :=
      inner_normalizedPanelLinearEquiv
        P Q hP hQ hsymbol x x
    rw [real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hinner
    nlinarith
      [norm_nonneg
        (normalizedPanelLinearEquiv P Q hP hQ x),
       norm_nonneg x]

@[simp]
theorem normalizedPanelLinearIsometryEquiv_apply_unitPanelBasis
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ)
    (i : Fin d) :
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
        (unitPanelBasis P hP i) =
      unitPanelBasis Q hQ i :=
  normalizedPanelLinearEquiv_apply_unitPanelBasis
    P Q hP hQ i

/-- The centered rank-zero face centroid of the canonical flag. -/
noncomputable def baseRadial {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hd : 0 < d) : E d :=
  flagCentroid P (regularBaseFlag P hP) ⟨0, hd⟩ -
    vertexCentroid P

/-- The panel-frame isometry carries the distinguished vertex ray to the
corresponding ray, with a positive scale factor. -/
theorem exists_pos_normalizedPanelLinearIsometryEquiv_baseRadial
    {d : ℕ} (P Q : ConvexPolytope d)
    (hP : P.IsRegular) (hQ : Q.IsRegular)
    (hd : 0 < d)
    (hsymbol : schlafliSymbol P hP = schlafliSymbol Q hQ) :
    ∃ a : ℝ, 0 < a ∧
      normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
          (baseRadial P hP hd) =
        a • baseRadial Q hQ hd := by
  let i₀ : Fin d := ⟨0, hd⟩
  let LP :=
    normalizedPanelLinearIsometryEquiv P Q hP hQ hsymbol
  let rP := baseRadial P hP hd
  let rQ := baseRadial Q hQ hd
  let uP : Fin d → E d := unitPanelBasis P hP
  let uQ : Fin d → E d := unitPanelBasis Q hQ
  have hPzero :
      inner ℝ rP (uP i₀) < 0 := by
    dsimp only [rP, uP]
    rw [baseRadial, unitPanelBasis_apply,
      unitPanelNormal, real_inner_smul_right]
    exact
      mul_neg_of_pos_of_neg
        (inv_pos.mpr
          (norm_pos_iff.mpr
            (panelNormal_ne_zero P hP
              (regularDiamond P hP)
              (regularBaseFlag P hP) i₀)))
        (inner_radial_panelNormal_neg P hP
          (regularDiamond P hP)
          (regularBaseFlag P hP) i₀)
  have hQzero :
      inner ℝ rQ (uQ i₀) < 0 := by
    dsimp only [rQ, uQ]
    rw [baseRadial, unitPanelBasis_apply,
      unitPanelNormal, real_inner_smul_right]
    exact
      mul_neg_of_pos_of_neg
        (inv_pos.mpr
          (norm_pos_iff.mpr
            (panelNormal_ne_zero Q hQ
              (regularDiamond Q hQ)
              (regularBaseFlag Q hQ) i₀)))
        (inner_radial_panelNormal_neg Q hQ
          (regularDiamond Q hQ)
          (regularBaseFlag Q hQ) i₀)
  have hmapZero : LP (uP i₀) = uQ i₀ := by
    exact
      normalizedPanelLinearIsometryEquiv_apply_unitPanelBasis
        P Q hP hQ hsymbol i₀
  have hLPzero :
      inner ℝ (LP rP) (uQ i₀) < 0 := by
    rw [← hmapZero, LP.inner_map_map]
    exact hPzero
  let a : ℝ :=
    inner ℝ (LP rP) (uQ i₀) /
      inner ℝ rQ (uQ i₀)
  have ha : 0 < a :=
    div_pos_of_neg_of_neg hLPzero hQzero
  refine ⟨a, ha, ?_⟩
  let v : E d := LP rP - a • rQ
  have horth (k : Fin d) :
      inner ℝ (uQ k) v = 0 := by
    by_cases hk : k = i₀
    · subst k
      rw [real_inner_comm v (uQ i₀)]
      dsimp only [v]
      rw [inner_sub_left, real_inner_smul_left]
      dsimp only [a]
      rw [div_mul_cancel₀ _ hQzero.ne]
      exact sub_self _
    · have hPk :
          inner ℝ rP (uP k) = 0 := by
        dsimp only [rP, uP]
        rw [baseRadial, unitPanelBasis_apply,
          unitPanelNormal, real_inner_smul_right,
          inner_radial_panelNormal_eq_zero
            P hP (regularDiamond P hP)
              (regularBaseFlag P hP) (Ne.symm hk),
          mul_zero]
      have hQk :
          inner ℝ rQ (uQ k) = 0 := by
        dsimp only [rQ, uQ]
        rw [baseRadial, unitPanelBasis_apply,
          unitPanelNormal, real_inner_smul_right,
          inner_radial_panelNormal_eq_zero
            Q hQ (regularDiamond Q hQ)
              (regularBaseFlag Q hQ) (Ne.symm hk),
          mul_zero]
      have hmapK : LP (uP k) = uQ k := by
        exact
          normalizedPanelLinearIsometryEquiv_apply_unitPanelBasis
            P Q hP hQ hsymbol k
      have hLPk :
          inner ℝ (uQ k) (LP rP) = 0 := by
        rw [← hmapK, LP.inner_map_map,
          real_inner_comm rP (uP k), hPk]
      have hQk' :
          inner ℝ (uQ k) rQ = 0 := by
        rw [real_inner_comm rQ (uQ k), hQk]
      dsimp only [v]
      rw [inner_sub_right, real_inner_smul_right,
        hLPk, hQk',
        mul_zero, sub_zero]
  have hvzero : v = 0 := by
    have hself : inner ℝ v v = 0 := by
      let B := unitPanelBasis Q hQ
      calc
        inner ℝ v v =
            inner ℝ
              (∑ k, (B.repr v k) • B k) v := by
          rw [B.sum_repr]
        _ = 0 := by
          simp only [sum_inner, real_inner_smul_left,
            B, uQ, horth, mul_zero, Finset.sum_const_zero]
    exact inner_self_eq_zero.mp hself
  exact sub_eq_zero.mp (by simpa only [v] using hvzero)

end Submission.SchlafliRigidity
