import Mathlib

/-! Adapted from: here:o033 -/

namespace Submission.Lib.IHarmRescaling

/-- An orthogonal frame expressed on the usual normed product of space and time. -/
structure OrthoFrame (m : ℕ) where
  map : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))
  inner_map : ∀ X Y, inner ℝ (map X) (map Y) = inner ℝ X.1 Y.1 + X.2 * Y.2

noncomputable def standardFrameMap (m : ℕ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))).prodCongr
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm).trans
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := 1)).symm

lemma standardFrameMap_inner (m : ℕ) (X Y : EuclideanSpace ℝ (Fin m) × ℝ) :
    inner ℝ (standardFrameMap m X) (standardFrameMap m Y) =
      inner ℝ X.1 Y.1 + X.2 * Y.2 := by
  change inner ℝ
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).symm
      ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin 1 => ℝ)).symm
        (WithLp.toLp 2 (X.1, (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm X.2))))
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).symm
      ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin 1 => ℝ)).symm
        (WithLp.toLp 2 (Y.1, (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm Y.2)))) = _
  rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    WithLp.prod_inner_apply]
  simp [PiLp.inner_apply, PiLp.equivOfUnique, PiLp.continuousLinearEquiv]
  change Y.2 * X.2 = X.2 * Y.2
  ring

noncomputable def standardFrame (m : ℕ) : OrthoFrame m :=
  ⟨standardFrameMap m, standardFrameMap_inner m⟩

namespace OrthoFrame

variable {m : ℕ}

lemma norm_sq (O : OrthoFrame m) (X : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖O.map X‖ ^ 2 = ‖X.1‖ ^ 2 + X.2 ^ 2 := by
  have h := O.inner_map X X
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  simpa only [pow_two] using h

lemma norm_horizontal (O : OrthoFrame m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖O.map (x, 0)‖ = ‖x‖ := by
  have h := O.norm_sq (x, 0)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at h
  nlinarith [norm_nonneg (O.map (x, 0)), norm_nonneg x]

lemma norm_axis (O : OrthoFrame m) : ‖O.map (0, 1)‖ = 1 := by
  have h := O.norm_sq (0, 1)
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, zero_add] at h
  nlinarith [norm_nonneg (O.map (0, 1))]

lemma inner_axis (O : OrthoFrame m) (X : EuclideanSpace ℝ (Fin m) × ℝ) :
    inner ℝ (O.map (0, 1)) (O.map X) = X.2 := by
  simp [O.inner_map]

lemma transverse (O : OrthoFrame m) (X : EuclideanSpace ℝ (Fin m) × ℝ) :
    O.map X - X.2 • O.map (0, 1) = O.map (X.1, 0) := by
  rw [← map_smul, ← map_sub]
  congr 1
  ext <;> simp

lemma norm_le (O : OrthoFrame m) (X : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖O.map X‖ ≤ ‖X.1‖ + |X.2| := by
  have h := O.norm_sq X
  nlinarith [norm_nonneg (O.map X), norm_nonneg X.1, abs_nonneg X.2,
    sq_abs X.2, mul_nonneg (norm_nonneg X.1) (abs_nonneg X.2)]

lemma norm_fst_le (O : OrthoFrame m) (X : EuclideanSpace ℝ (Fin m) × ℝ) :
    ‖X.1‖ ≤ ‖O.map X‖ := by
  have h := O.norm_sq X
  nlinarith [norm_nonneg (O.map X), norm_nonneg X.1, sq_nonneg X.2]

lemma abs_snd_le (O : OrthoFrame m) (X : EuclideanSpace ℝ (Fin m) × ℝ) :
    |X.2| ≤ ‖O.map X‖ := by
  have h := O.norm_sq X
  nlinarith [norm_nonneg (O.map X), abs_nonneg X.2, sq_abs X.2, sq_nonneg ‖X.1‖]

end OrthoFrame

/-- Reflecting the standard final direction onto the fitted axis chooses the moving frame. -/
noncomputable def fittedFrame {m : ℕ} (N : EuclideanSpace ℝ (Fin (m + 1))) : OrthoFrame m where
  map := (standardFrame m).map.trans
    ((ℝ ∙ ((standardFrame m).map (0, 1) - N))ᗮ.reflection).toContinuousLinearEquiv
  inner_map X Y := by
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
    change inner ℝ
      (((ℝ ∙ ((standardFrame m).map (0, 1) - N))ᗮ.reflection) ((standardFrame m).map X))
      (((ℝ ∙ ((standardFrame m).map (0, 1) - N))ᗮ.reflection) ((standardFrame m).map Y)) = _
    rw [LinearIsometryEquiv.inner_map_map, (standardFrame m).inner_map]

lemma fittedFrame_axis {m : ℕ} (N : EuclideanSpace ℝ (Fin (m + 1))) (hN : ‖N‖ = 1) :
    (fittedFrame N).map (0, 1) = N := by
  exact Submodule.reflection_sub ((standardFrame m).norm_axis.trans hN.symm)

end Submission.Lib.IHarmRescaling
