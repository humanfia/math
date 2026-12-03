/-
Adapted from: here:o107
Written in this tree by x0353, commits b38e8db through 29b5a36.
-/
import Submission.Lib.K4HorizontalCoercivity.HorizontalAlgebra

/-!
Smooth differential operators for the horizontal model of paper Lemma 8.6.
The space of smooth functions is bundled as a submodule, so composition and
commutators are genuine endomorphism operations.
-/

namespace Submission.Lib.K4HorizontalCoercivity

noncomputable section

open scoped ContDiff

section SmoothOperators

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth real functions, with their pointwise real vector space structure. -/
def smoothSpace : Submodule ℝ (E → ℝ) where
  carrier := {f : E → ℝ | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E => (0 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f at hf
    exact hf.const_smul c

theorem smoothSpace_contDiff (f : smoothSpace E) :
    ContDiff ℝ ∞ (f : E → ℝ) := f.property

variable {E}

/-- Differentiation along a smooth vector field preserves smooth functions. -/
def fieldOperator (V : E → E) (hV : ContDiff ℝ ∞ V) :
    Module.End ℝ (smoothSpace E) where
  toFun f := ⟨fun x => fderiv ℝ (f : E → ℝ) x (V x), by
    change ContDiff ℝ ∞ (fun x => fderiv ℝ (f : E → ℝ) x (V x))
    exact ((smoothSpace_contDiff E f).fderiv_right (by simp)).clm_apply hV⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ ((f : E → ℝ) + (g : E → ℝ)) x (V x) = _
    rw [fderiv_add (((smoothSpace_contDiff E f).differentiable (by simp)) x)
      (((smoothSpace_contDiff E g).differentiable (by simp)) x)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (c • (f : E → ℝ)) x (V x) = _
    rw [fderiv_const_smul (((smoothSpace_contDiff E f).differentiable (by simp)) x) c]
    rfl

theorem fieldOperator_apply (V : E → E) (hV : ContDiff ℝ ∞ V)
    (f : smoothSpace E) (x : E) :
    (fieldOperator V hV f : E → ℝ) x = fderiv ℝ f x (V x) := rfl

/-- The action of the Lie bracket is the commutator of the two actions. -/
theorem fieldOperator_bracket (V W : E → E) (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) :
    fieldOperator V hV * fieldOperator W hW -
      fieldOperator W hW * fieldOperator V hV =
    fieldOperator (VectorField.lieBracket ℝ V W)
      (hV.lieBracket_vectorField hW (by simp)) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun q => fderiv ℝ (f : E → ℝ) q (W q)) x (V x) -
      fderiv ℝ (fun q => fderiv ℝ (f : E → ℝ) q (V q)) x (W x) = _
  exact (VectorField.fderiv_apply_lieBracket (smoothSpace_contDiff E f).contDiffAt (by simp)
    ((hW.differentiable (by simp)) x) ((hV.differentiable (by simp)) x)).symm

end SmoothOperators

section HorizontalFields

abbrev HorizontalBase := Fin 3 → ℝ

def horizontalFieldDX : HorizontalBase →L[ℝ] HorizontalBase :=
  ContinuousLinearMap.pi ![0, 0, -(ContinuousLinearMap.proj 1)]

def horizontalFieldDZ : HorizontalBase →L[ℝ] HorizontalBase :=
  ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.proj 0]

def horizontalFieldX (q : HorizontalBase) : HorizontalBase :=
  ![1, 0, 0] + horizontalFieldDX q

def horizontalFieldZ (q : HorizontalBase) : HorizontalBase :=
  ![0, 1, 0] + horizontalFieldDZ q

def horizontalFieldT (_ : HorizontalBase) : HorizontalBase := ![0, 0, 2]

theorem contDiff_horizontalFieldX : ContDiff ℝ ∞ horizontalFieldX :=
  contDiff_const.add horizontalFieldDX.contDiff

theorem contDiff_horizontalFieldZ : ContDiff ℝ ∞ horizontalFieldZ :=
  contDiff_const.add horizontalFieldDZ.contDiff

theorem contDiff_horizontalFieldT : ContDiff ℝ ∞ horizontalFieldT := contDiff_const

theorem horizontalFieldX_hasFDerivAt (q : HorizontalBase) :
    HasFDerivAt horizontalFieldX horizontalFieldDX q :=
  HasFDerivAt.const_add _ horizontalFieldDX.hasFDerivAt

theorem horizontalFieldZ_hasFDerivAt (q : HorizontalBase) :
    HasFDerivAt horizontalFieldZ horizontalFieldDZ q :=
  HasFDerivAt.const_add _ horizontalFieldDZ.hasFDerivAt

theorem horizontalFieldT_hasFDerivAt (q : HorizontalBase) :
    HasFDerivAt horizontalFieldT (0 : HorizontalBase →L[ℝ] HorizontalBase) q :=
  hasFDerivAt_const _ _

theorem horizontalField_bracket :
    VectorField.lieBracket ℝ horizontalFieldX horizontalFieldZ = horizontalFieldT := by
  funext q
  ext i
  fin_cases i <;>
    simp [VectorField.lieBracket, (horizontalFieldX_hasFDerivAt q).fderiv,
      (horizontalFieldZ_hasFDerivAt q).fderiv, horizontalFieldDX, horizontalFieldDZ,
      horizontalFieldX, horizontalFieldZ, horizontalFieldT, Matrix.vecHead, Matrix.vecTail] <;>
    norm_num

theorem horizontalField_bracket_XT :
    VectorField.lieBracket ℝ horizontalFieldX horizontalFieldT = 0 := by
  funext q
  ext i
  fin_cases i <;>
    simp [VectorField.lieBracket, (horizontalFieldX_hasFDerivAt q).fderiv,
      (horizontalFieldT_hasFDerivAt q).fderiv,
      horizontalFieldDX, horizontalFieldT]

theorem horizontalField_bracket_ZT :
    VectorField.lieBracket ℝ horizontalFieldZ horizontalFieldT = 0 := by
  funext q
  ext i
  fin_cases i <;>
    simp [VectorField.lieBracket, (horizontalFieldZ_hasFDerivAt q).fderiv,
      (horizontalFieldT_hasFDerivAt q).fderiv,
      horizontalFieldDZ, horizontalFieldT]

/-- Horizontal differentiation acting on smooth functions. -/
def smoothHorizontalX : Module.End ℝ (smoothSpace HorizontalBase) :=
  fieldOperator horizontalFieldX contDiff_horizontalFieldX

def smoothHorizontalZ : Module.End ℝ (smoothSpace HorizontalBase) :=
  fieldOperator horizontalFieldZ contDiff_horizontalFieldZ

def smoothHorizontalT : Module.End ℝ (smoothSpace HorizontalBase) :=
  fieldOperator horizontalFieldT contDiff_horizontalFieldT

theorem smoothHorizontal_bracket :
    smoothHorizontalX * smoothHorizontalZ - smoothHorizontalZ * smoothHorizontalX =
      smoothHorizontalT := by
  simpa only [smoothHorizontalX, smoothHorizontalZ, smoothHorizontalT,
    horizontalField_bracket] using fieldOperator_bracket horizontalFieldX
    horizontalFieldZ contDiff_horizontalFieldX contDiff_horizontalFieldZ

theorem fieldOperator_zero :
    fieldOperator (0 : HorizontalBase → HorizontalBase) contDiff_const = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext q
  simp [fieldOperator_apply]

theorem smoothHorizontalT_central_X : Commute smoothHorizontalX smoothHorizontalT := by
  apply sub_eq_zero.mp
  simpa only [smoothHorizontalX, smoothHorizontalT, horizontalField_bracket_XT,
    fieldOperator_zero] using
    fieldOperator_bracket horizontalFieldX horizontalFieldT
      contDiff_horizontalFieldX contDiff_horizontalFieldT

theorem smoothHorizontalT_central_Z : Commute smoothHorizontalZ smoothHorizontalT := by
  apply sub_eq_zero.mp
  simpa only [smoothHorizontalZ, smoothHorizontalT, horizontalField_bracket_ZT,
    fieldOperator_zero] using
    fieldOperator_bracket horizontalFieldZ horizontalFieldT
      contDiff_horizontalFieldZ contDiff_horizontalFieldT

end HorizontalFields

end

end Submission.Lib.K4HorizontalCoercivity
