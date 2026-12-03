/-
Adapted from: here:o107
Written in this tree by x0353, commits b38e8db through 29b5a36.
-/
import Submission.Lib.K4HorizontalCoercivity.SmoothHorizontal
import Submission.Lib.K4HorizontalCoercivity.HessianBasis

/-! Pointwise Hessian recovery from differentiated horizontal Hessian estimates. -/

namespace Submission.Lib.K4HorizontalCoercivity

noncomputable section

open scoped ContDiff

def smoothEval (q : HorizontalBase) : smoothSpace HorizontalBase →ₗ[ℝ] ℝ :=
  (LinearMap.proj q).comp (smoothSpace HorizontalBase).subtype

theorem smoothEval_apply (q : HorizontalBase) (f : smoothSpace HorizontalBase) :
    smoothEval q f = (f : HorizontalBase → ℝ) q := rfl

theorem fieldOperator_second_apply
    (V W : HorizontalBase → HorizontalBase) (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (f : smoothSpace HorizontalBase) (q : HorizontalBase) :
    smoothEval q (fieldOperator V hV (fieldOperator W hW f)) =
      fderiv ℝ (fderiv ℝ (f : HorizontalBase → ℝ)) q (V q) (W q) +
        fderiv ℝ (f : HorizontalBase → ℝ) q (fderiv ℝ W q (V q)) := by
  change fderiv ℝ (fun x => fderiv ℝ (f : HorizontalBase → ℝ) x (W x)) q (V q) = _
  rw [fderiv_clm_apply
    ((((smoothSpace_contDiff _ f).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q)
    ((hW.differentiable (by simp)) q)]
  simp [add_comm]

def smoothHessian (f : smoothSpace HorizontalBase) (q : HorizontalBase) :
    HorizontalBase →L[ℝ] HorizontalBase →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (f : HorizontalBase → ℝ)) q

theorem smoothHessian_symm (f : smoothSpace HorizontalBase) (q u v : HorizontalBase) :
    smoothHessian f q u v = smoothHessian f q v u :=
  (smoothSpace_contDiff _ f).contDiffAt.isSymmSndFDerivAt (by simp) u v

theorem horizontalFieldX_eq (q : HorizontalBase) :
    horizontalFieldX q = ![1, 0, -q 1] := by
  ext i
  fin_cases i <;>
    simp [horizontalFieldX, horizontalFieldDX]

theorem horizontalFieldZ_eq (q : HorizontalBase) :
    horizontalFieldZ q = ![0, 1, q 0] := by
  ext i
  fin_cases i <;>
    simp [horizontalFieldZ, horizontalFieldDZ]

theorem horizontalFieldDX_X (q : HorizontalBase) :
    horizontalFieldDX (horizontalFieldX q) = 0 := by
  ext i
  fin_cases i <;> simp [horizontalFieldDX, horizontalFieldX_eq]

theorem horizontalFieldDZ_Z (q : HorizontalBase) :
    horizontalFieldDZ (horizontalFieldZ q) = 0 := by
  ext i
  fin_cases i <;> simp [horizontalFieldDZ, horizontalFieldZ_eq]

theorem horizontalFieldDX_T (q : HorizontalBase) :
    horizontalFieldDX (horizontalFieldT q) = 0 := by
  ext i
  fin_cases i <;> simp [horizontalFieldDX, horizontalFieldT]

theorem horizontalFieldDZ_T (q : HorizontalBase) :
    horizontalFieldDZ (horizontalFieldT q) = 0 := by
  ext i
  fin_cases i <;> simp [horizontalFieldDZ, horizontalFieldT]

theorem horizontalField_cross_cancel (q : HorizontalBase) :
    horizontalFieldDZ (horizontalFieldX q) + horizontalFieldDX (horizontalFieldZ q) = 0 := by
  ext i
  fin_cases i <;>
    simp [horizontalFieldDX, horizontalFieldDZ, horizontalFieldX_eq, horizontalFieldZ_eq]

/-- Six identities identify all entries of the ordinary Hessian in the horizontal frame. -/
theorem smooth_horizontal_hessian_identities (f : smoothSpace HorizontalBase)
    (q : HorizontalBase) :
    smoothEval q (smoothHorizontalX (smoothHorizontalX f)) =
        smoothHessian f q (horizontalFieldX q) (horizontalFieldX q) ∧
    smoothEval q (smoothHorizontalZ (smoothHorizontalZ f)) =
        smoothHessian f q (horizontalFieldZ q) (horizontalFieldZ q) ∧
    smoothEval q (smoothHorizontalX (smoothHorizontalZ f) +
        smoothHorizontalZ (smoothHorizontalX f)) =
        2 * smoothHessian f q (horizontalFieldX q) (horizontalFieldZ q) ∧
    smoothEval q (smoothHorizontalT (smoothHorizontalX f)) =
        smoothHessian f q (horizontalFieldT q) (horizontalFieldX q) ∧
    smoothEval q (smoothHorizontalT (smoothHorizontalZ f)) =
        smoothHessian f q (horizontalFieldT q) (horizontalFieldZ q) ∧
    smoothEval q (smoothHorizontalT (smoothHorizontalT f)) =
        smoothHessian f q (horizontalFieldT q) (horizontalFieldT q) := by
  have hx := (horizontalFieldX_hasFDerivAt q).fderiv
  have hz := (horizontalFieldZ_hasFDerivAt q).fderiv
  have ht := (horizontalFieldT_hasFDerivAt q).fderiv
  have hXX := horizontalFieldDX_X q
  have hZZ := horizontalFieldDZ_Z q
  have hTX := horizontalFieldDX_T q
  have hTZ := horizontalFieldDZ_T q
  have hcross := horizontalField_cross_cancel q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [smoothHorizontalX, fieldOperator_second_apply, hx, hXX, smoothHessian]
  · simp [smoothHorizontalZ, fieldOperator_second_apply, hz, hZZ, smoothHessian]
  · rw [map_add]
    simp only [smoothHorizontalX, smoothHorizontalZ, fieldOperator_second_apply,
      hx, hz]
    rw [show fderiv ℝ (fderiv ℝ (f : HorizontalBase → ℝ)) q
        (horizontalFieldZ q) (horizontalFieldX q) =
        smoothHessian f q (horizontalFieldX q) (horizontalFieldZ q) from
      smoothHessian_symm f q _ _]
    have hc := congrArg (fderiv ℝ (f : HorizontalBase → ℝ) q) hcross
    simp only [map_add, map_zero] at hc
    dsimp [smoothHessian]
    linarith
  · simp [smoothHorizontalT, smoothHorizontalX, fieldOperator_second_apply, hx, hTX,
      smoothHessian]
  · simp [smoothHorizontalT, smoothHorizontalZ, fieldOperator_second_apply, hz, hTZ,
      smoothHessian]
  · simp [smoothHorizontalT, fieldOperator_second_apply, ht, smoothHessian]

/-- Bounds through two horizontal derivatives of the horizontal Hessians control
every ordinary second derivative. This is the coercive step in Lemma 8.6. -/
theorem smooth_horizontal_coercivity (f : smoothSpace HorizontalBase)
    (q : HorizontalBase) (K E : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E)
    (hqt : |q 0| ≤ K) (hqz : |q 1| ≤ K)
    (hbase : |smoothEval q (smoothHorizontalX (smoothHorizontalX f))| ≤ E ∧
      |smoothEval q (smoothHorizontalZ (smoothHorizontalZ f))| ≤ E ∧
      |smoothEval q (smoothHorizontalX (smoothHorizontalZ f) +
        smoothHorizontalZ (smoothHorizontalX f))| ≤ E)
    (hfirst :
      |smoothEval q (smoothHorizontalX (smoothHorizontalX (smoothHorizontalZ f) +
        smoothHorizontalZ (smoothHorizontalX f)))| ≤ E ∧
      |smoothEval q (smoothHorizontalZ (smoothHorizontalX (smoothHorizontalX f)))| ≤ E ∧
      |smoothEval q (smoothHorizontalZ (smoothHorizontalX (smoothHorizontalZ f) +
        smoothHorizontalZ (smoothHorizontalX f)))| ≤ E ∧
      |smoothEval q (smoothHorizontalX (smoothHorizontalZ (smoothHorizontalZ f)))| ≤ E)
    (hsecond :
      |smoothEval q (smoothHorizontalX (smoothHorizontalX
        (smoothHorizontalZ (smoothHorizontalZ f))))| ≤ E ∧
      |smoothEval q (smoothHorizontalZ (smoothHorizontalZ
        (smoothHorizontalX (smoothHorizontalX f))))| ≤ E ∧
      |smoothEval q (smoothHorizontalX (smoothHorizontalZ
        (smoothHorizontalX (smoothHorizontalZ f) + smoothHorizontalZ (smoothHorizontalX f))))| ≤ E ∧
      |smoothEval q (smoothHorizontalZ (smoothHorizontalX
        (smoothHorizontalX (smoothHorizontalZ f) + smoothHorizontalZ (smoothHorizontalX f))))| ≤ E) :
    ∀ i j : Fin 3, |smoothHessian f q (Pi.single i 1) (Pi.single j 1)| ≤ 8 * K ^ 2 * E := by
  rcases hbase with ⟨hxx, hzz, hsym⟩
  rcases hfirst with ⟨hXsym, hZXX, hZsym, hXZZ⟩
  rcases hsecond with ⟨hXXZZ, hZZXX, hXZsym, hZXsym⟩
  rcases horizontal_vertical_bounds smoothHorizontalX smoothHorizontalZ smoothHorizontalT
      (smoothEval q) smoothHorizontal_bracket smoothHorizontalT_central_X
      smoothHorizontalT_central_Z f E hXsym hZXX hZsym hXZZ hXXZZ hZZXX hXZsym hZXsym
      with ⟨htx, htz, htt⟩
  rcases smooth_horizontal_hessian_identities f q with ⟨hx, hz, hs, htx', htz', htt'⟩
  rw [hx] at hxx
  rw [hz] at hzz
  rw [hs] at hsym
  rw [htx'] at htx
  rw [htz'] at htz
  rw [htt'] at htt
  have hxx2 : |smoothHessian f q (horizontalFieldX q) (horizontalFieldX q)| ≤ 2 * E :=
    by linarith
  have hzz2 : |smoothHessian f q (horizontalFieldZ q) (horizontalFieldZ q)| ≤ 2 * E :=
    by linarith
  have hxz2 : |smoothHessian f q (horizontalFieldX q) (horizontalFieldZ q)| ≤ 2 * E := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsym
    linarith
  have hzx2 : |smoothHessian f q (horizontalFieldZ q) (horizontalFieldX q)| ≤ 2 * E := by
    rw [smoothHessian_symm f q]
    exact hxz2
  have htx2 : |smoothHessian f q (horizontalFieldT q) (horizontalFieldX q)| ≤ 2 * E :=
    by linarith
  have htz2 : |smoothHessian f q (horizontalFieldT q) (horizontalFieldZ q)| ≤ 2 * E :=
    by linarith
  have hxt2 : |smoothHessian f q (horizontalFieldX q) (horizontalFieldT q)| ≤ 2 * E := by
    rw [smoothHessian_symm f q]
    exact htx2
  have hzt2 : |smoothHessian f q (horizontalFieldZ q) (horizontalFieldT q)| ≤ 2 * E := by
    rw [smoothHessian_symm f q]
    exact htz2
  simp only [horizontalFieldX_eq, horizontalFieldZ_eq, horizontalFieldT] at hxx2 hzz2 hxz2 hzx2 htx2 htz2 hxt2 hzt2 htt
  have hframe : ∀ i j, |smoothHessian f q
      (horizontalBasis (q 0) (q 1) i) (horizontalBasis (q 0) (q 1) j)| ≤ 2 * E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [horizontalBasis]
    all_goals
      first
      | exact hxx2
      | exact hzz2
      | exact hxz2
      | exact hzx2
      | exact htx2
      | exact htz2
      | exact hxt2
      | exact hzt2
      | exact htt
  intro i j
  calc
    _ ≤ 4 * K ^ 2 * (2 * E) := horizontalBasis_hessian_bound
      (smoothHessian f q) (q 0) (q 1) K (2 * E) hK (by positivity) hqt hqz hframe i j
    _ = _ := by ring

theorem coe_smoothHorizontalX (f : smoothSpace HorizontalBase) :
    (smoothHorizontalX f : HorizontalBase → ℝ) =
      fun q => fderiv ℝ (f : HorizontalBase → ℝ) q ![1, 0, -q 1] := by
  funext q
  change fderiv ℝ (f : HorizontalBase → ℝ) q (horizontalFieldX q) = _
  rw [horizontalFieldX_eq]

theorem coe_smoothHorizontalZ (f : smoothSpace HorizontalBase) :
    (smoothHorizontalZ f : HorizontalBase → ℝ) =
      fun q => fderiv ℝ (f : HorizontalBase → ℝ) q ![0, 1, q 0] := by
  funext q
  change fderiv ℝ (f : HorizontalBase → ℝ) q (horizontalFieldZ q) = _
  rw [horizontalFieldZ_eq]

/-- A Mathlib-only form of the horizontal coercivity estimate, suitable for a frozen leaf. -/
theorem horizontal_coercivity_expanded :
    (fun X Z : (((Fin 3 → ℝ) → ℝ) → (Fin 3 → ℝ) → ℝ) =>
      ∀ f : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      ∀ (q : Fin 3 → ℝ) (K E : ℝ), 1 ≤ K → 0 ≤ E → |q 0| ≤ K → |q 1| ≤ K →
      (|X (X f) q| ≤ E ∧ |Z (Z f) q| ≤ E ∧ |X (Z f) q + Z (X f) q| ≤ E) →
      (|X (fun p => X (Z f) p + Z (X f) p) q| ≤ E ∧
        |Z (X (X f)) q| ≤ E ∧
        |Z (fun p => X (Z f) p + Z (X f) p) q| ≤ E ∧
        |X (Z (Z f)) q| ≤ E) →
      (|X (X (Z (Z f))) q| ≤ E ∧ |Z (Z (X (X f))) q| ≤ E ∧
        |X (Z (fun p => X (Z f) p + Z (X f) p)) q| ≤ E ∧
        |Z (X (fun p => X (Z f) p + Z (X f) p)) q| ≤ E) →
      ∀ i j : Fin 3,
        |fderiv ℝ (fderiv ℝ f) q (Pi.single i 1) (Pi.single j 1)| ≤ 8 * K ^ 2 * E)
    (fun f q => fderiv ℝ f q ![1, 0, -q 1])
    (fun f q => fderiv ℝ f q ![0, 1, q 0]) := by
  intro f hf q K E hK hE ht hz hbase hfirst hsecond
  refine smooth_horizontal_coercivity ⟨f, hf⟩ q K E hK hE ht hz ?_ ?_ ?_
  · simpa only [smoothEval_apply, coe_smoothHorizontalX, coe_smoothHorizontalZ,
      Submodule.coe_add, Pi.add_def] using hbase
  · simpa only [smoothEval_apply, coe_smoothHorizontalX, coe_smoothHorizontalZ,
      Submodule.coe_add, Pi.add_def] using hfirst
  · simpa only [smoothEval_apply, coe_smoothHorizontalX, coe_smoothHorizontalZ,
      Submodule.coe_add, Pi.add_def] using hsecond

end

end Submission.Lib.K4HorizontalCoercivity
