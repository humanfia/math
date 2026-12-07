import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.RoundDefectBound
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.TensorInterpolation

/-!
# Second covariant derivatives

* `plainR`, `plainDR`, `plainDDR`: the curvature tensor of the frozen statement and its first
  two covariant derivatives, written on plain fields exactly as there; on smooth fields they
  are the iterated `covariantTensorDerivative` of `curvatureTensor`.
* On fields with vanishing covariant derivative at `x`, the second covariant derivative of the
  round defect is the round defect built from the second covariant derivative of curvature,
  so it is bounded by `4 C` when that one is bounded by `C`.
-/

open Bundle Function Finset
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open LeanEval.Geometry.SphereTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The curvature tensor `R(X,Y,Z,W) = ⟨curv X Y W, Z⟩` of the frozen statement. -/
noncomputable def plainR (X Y Z W : (x : M) → TangentSpace I x) (y : M) : ℝ :=
  inner ℝ (curv cov X Y W y) (Z y)

/-- Its covariant derivative, as in the frozen statement. -/
noncomputable def plainDR (V X Y Z W : (x : M) → TangentSpace I x) (y : M) : ℝ :=
  mvfderiv I (plainR cov X Y Z W) y (V y) - plainR cov (fun z => cov X z (V z)) Y Z W y -
    plainR cov X (fun z => cov Y z (V z)) Z W y - plainR cov X Y (fun z => cov Z z (V z)) W y -
    plainR cov X Y Z (fun z => cov W z (V z)) y

/-- Its second covariant derivative, as in the frozen statement. -/
noncomputable def plainDDR (U V X Y Z W : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (plainDR cov V X Y Z W) x (U x) - plainDR cov (fun z => cov V z (U z)) X Y Z W x -
    plainDR cov V (fun z => cov X z (U z)) Y Z W x -
    plainDR cov V X (fun z => cov Y z (U z)) Z W x -
    plainDR cov V X Y (fun z => cov Z z (U z)) W x -
    plainDR cov V X Y Z (fun z => cov W z (U z)) x

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [cov.ContMDiffCovariantDerivative ∞]

lemma plainR_eq (htor : cov.torsion = 0) (X Y Z W : Fields I M) :
    plainR cov X Y Z W = ⇑(curvatureTensor cov htor ![X, Y, W, Z]) := by
  funext y
  rw [curvatureTensor_apply]
  rfl

lemma plainDR_eq (htor : cov.torsion = 0) (V X Y Z W : Fields I M) :
    plainDR cov V X Y Z W =
      ⇑(covariantTensorDerivative cov (curvatureTensor cov htor) (Fin.cons V ![X, Y, W, Z])) := by
  funext y
  rw [covariantTensorDerivative_apply, Fin.sum_univ_four]
  change mvfderiv I (plainR cov X Y Z W) y (V y) -
      plainR cov (fieldConnection cov V X) Y Z W y -
      plainR cov X (fieldConnection cov V Y) Z W y -
      plainR cov X Y (fieldConnection cov V Z) W y -
      plainR cov X Y Z (fieldConnection cov V W) y = _
  rw [plainR_eq cov htor, plainR_eq cov htor, plainR_eq cov htor, plainR_eq cov htor,
    plainR_eq cov htor]
  have h0 : update ![X, Y, W, Z] 0 (fieldConnection cov V (![X, Y, W, Z] 0)) =
      ![fieldConnection cov V X, Y, W, Z] := by
    funext i; fin_cases i <;> rfl
  have h1 : update ![X, Y, W, Z] 1 (fieldConnection cov V (![X, Y, W, Z] 1)) =
      ![X, fieldConnection cov V Y, W, Z] := by
    funext i; fin_cases i <;> rfl
  have h2 : update ![X, Y, W, Z] 2 (fieldConnection cov V (![X, Y, W, Z] 2)) =
      ![X, Y, fieldConnection cov V W, Z] := by
    funext i; fin_cases i <;> rfl
  have h3 : update ![X, Y, W, Z] 3 (fieldConnection cov V (![X, Y, W, Z] 3)) =
      ![X, Y, W, fieldConnection cov V Z] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3]
  ring

lemma plainDDR_eq (htor : cov.torsion = 0) (U V X Y Z W : Fields I M) (x : M) :
    plainDDR cov U V X Y Z W x =
      covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
        (Fin.cons U (Fin.cons V ![X, Y, W, Z])) x := by
  rw [covariantTensorDerivative_apply, Fin.sum_univ_five]
  change mvfderiv I (plainDR cov V X Y Z W) x (U x) -
      plainDR cov (fieldConnection cov U V) X Y Z W x -
      plainDR cov V (fieldConnection cov U X) Y Z W x -
      plainDR cov V X (fieldConnection cov U Y) Z W x -
      plainDR cov V X Y (fieldConnection cov U Z) W x -
      plainDR cov V X Y Z (fieldConnection cov U W) x = _
  rw [plainDR_eq cov htor, plainDR_eq cov htor, plainDR_eq cov htor, plainDR_eq cov htor,
    plainDR_eq cov htor, plainDR_eq cov htor]
  have h0 : update (Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 0
      (fieldConnection cov U ((Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 0)) =
      Fin.cons (fieldConnection cov U V) ![X, Y, W, Z] := by
    funext i; fin_cases i <;> rfl
  have h1 : update (Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 1
      (fieldConnection cov U ((Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 1)) =
      Fin.cons V ![fieldConnection cov U X, Y, W, Z] := by
    funext i; fin_cases i <;> rfl
  have h2 : update (Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 2
      (fieldConnection cov U ((Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 2)) =
      Fin.cons V ![X, fieldConnection cov U Y, W, Z] := by
    funext i; fin_cases i <;> rfl
  have h3 : update (Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 3
      (fieldConnection cov U ((Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 3)) =
      Fin.cons V ![X, Y, fieldConnection cov U W, Z] := by
    funext i; fin_cases i <;> rfl
  have h4 : update (Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 4
      (fieldConnection cov U ((Fin.cons V ![X, Y, W, Z] : Fin 5 → Fields I M) 4)) =
      Fin.cons V ![X, Y, W, fieldConnection cov U Z] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3, h4]
  ring

section Normal

variable {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)

include F in
/-- On fields with vanishing covariant derivative at `x`, the second covariant derivative of
the round defect only falls on the curvature factors. -/
lemma second_roundDefect_normal (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (W U : Fields I M) (Z : Fin (4 + 4) → Fields I M) (x : M)
    (hU : cov U x = 0) (hZ : ∀ i, cov (Z i) x = 0) :
    covariantTensorDerivative cov (covariantTensorDerivative cov (roundDefect cov htor))
        (Fin.cons W (Fin.cons U Z)) x =
      covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
          (Fin.cons W (Fin.cons U (fun i => Z (Fin.castAdd 4 i)))) x *
          unitRoundTensor (fun j => Z (Fin.natAdd 4 j)) x -
        unitRoundTensor (fun i => Z (Fin.castAdd 4 i)) x *
          covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
            (Fin.cons W (Fin.cons U (fun j => Z (Fin.natAdd 4 j)))) x := by
  set ZL : Fin 4 → Fields I M := fun i => Z (Fin.castAdd 4 i)
  set ZR : Fin 4 → Fields I M := fun j => Z (Fin.natAdd 4 j)
  have hUZ : ∀ i, cov ((Fin.cons U Z : Fin (4 + 4 + 1) → Fields I M) i) x = 0 := by
    intro i
    refine Fin.cases hU (fun j => ?_) i
    simpa only [Fin.cons_succ] using hZ j
  have hUL : ∀ i, cov ((Fin.cons U ZL : Fin (4 + 1) → Fields I M) i) x = 0 := by
    intro i
    refine Fin.cases hU (fun j => ?_) i
    simpa only [Fin.cons_succ] using hZ _
  have hUR : ∀ i, cov ((Fin.cons U ZR : Fin (4 + 1) → Fields I M) i) x = 0 := by
    intro i
    refine Fin.cases hU (fun j => ?_) i
    simpa only [Fin.cons_succ] using hZ _
  rw [covariantTensorDerivative_of_normal F cov _ W (Fin.cons U Z) x hUZ]
  set a := covariantTensorDerivative cov (curvatureTensor cov htor) (Fin.cons U ZL)
  set b := unitRoundTensor (I := I) (M := M) ZR
  set c := unitRoundTensor (I := I) (M := M) ZL
  set d := covariantTensorDerivative cov (curvatureTensor cov htor) (Fin.cons U ZR)
  have hfun : ⇑(covariantTensorDerivative cov (roundDefect cov htor) (Fin.cons U Z)) =
      fun y => a y * b y - c y * d y :=
    funext fun y => covariantTensorDerivative_roundDefect cov htor hmet U Z y
  have ha := a.contMDiff.mdifferentiable (by simp) x
  have hb := b.contMDiff.mdifferentiable (by simp) x
  have hc := c.contMDiff.mdifferentiable (by simp) x
  have hd := d.contMDiff.mdifferentiable (by simp) x
  have hda : mvfderiv I a x (W x) =
      covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
        (Fin.cons W (Fin.cons U ZL)) x :=
    (covariantTensorDerivative_of_normal F cov _ W (Fin.cons U ZL) x hUL).symm
  have hdd : mvfderiv I d x (W x) =
      covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
        (Fin.cons W (Fin.cons U ZR)) x :=
    (covariantTensorDerivative_of_normal F cov _ W (Fin.cons U ZR) x hUR).symm
  have hdb : mvfderiv I b x (W x) = 0 := by
    rw [← covariantTensorDerivative_of_normal F cov _ W ZR x (fun j => hZ _)]
    exact covariantTensorDerivative_unitRound cov hmet W ZR x
  have hdc : mvfderiv I c x (W x) = 0 := by
    rw [← covariantTensorDerivative_of_normal F cov _ W ZL x (fun j => hZ _)]
    exact covariantTensorDerivative_unitRound cov hmet W ZL x
  have hab : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => a y * b y) x := ha.mul hb
  have hcd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => c y * d y) x := hc.mul hd
  rw [hfun, mvfderiv_fun_sub (g := fun y => a y * b y) (g' := fun y => c y * d y) hab hcd,
    mvfderiv_fun_mul ha hb, mvfderiv_fun_mul hc hd]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hda, hdb, hdc, hdd]
  ring

include F in
/-- A bound `C` on the second covariant derivative of curvature bounds the second covariant
derivative of the round defect by `4 C`, on unit vectors. -/
lemma second_roundDefect_bound (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (C : ℝ)
    (hddA : ∀ (X : Fin (4 + 1 + 1) → Fields I M) (x : M),
      (∀ i, inner ℝ (X i x) (X i x) = 1) →
      |covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
        X x| ≤ C)
    (X : Fin (4 + 4 + 1 + 1) → Fields I M) (x : M)
    (hX : ∀ i, inner ℝ (X i x) (X i x) = 1) :
    |covariantTensorDerivative cov (covariantTensorDerivative cov (roundDefect cov htor)) X x| ≤
      4 * C := by
  choose Y hY hdY using fun i => exists_normal_field cov x (X i x)
  have hYu : ∀ i, inner ℝ (Y i x) (Y i x) = 1 := fun i => by rw [hY i]; exact hX i
  rw [smoothTensor_congr F _ X Y x (fun i => (hY i).symm)]
  set W := Y 0
  set U := Y 1
  set Z : Fin (4 + 4) → Fields I M := fun i => Y i.succ.succ
  have hYeq : Y = Fin.cons W (Fin.cons U Z) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i
  rw [hYeq, second_roundDefect_normal cov F htor hmet W U Z x (hdY 1) (fun i => hdY _)]
  have hunit (V : Fin (4 + 1 + 1) → Fields I M) (hV : V = Fin.cons W (Fin.cons U
      (fun i => Z (Fin.castAdd 4 i))) ∨ V = Fin.cons W (Fin.cons U (fun j => Z (Fin.natAdd 4 j)))) :
      ∀ i, inner ℝ (V i x) (V i x) = 1 := by
    intro i
    rcases hV with rfl | rfl <;>
      exact Fin.cases (hYu 0) (fun j => Fin.cases (hYu 1) (fun k => hYu _) j) i
  have h1 := hddA _ x (hunit _ (Or.inl rfl))
  have h2 := hddA _ x (hunit _ (Or.inr rfl))
  have h3 := abs_unitRoundTensor_le (fun i => Z (Fin.castAdd 4 i)) x (fun i => hYu _)
  have h4 := abs_unitRoundTensor_le (fun j => Z (Fin.natAdd 4 j)) x (fun i => hYu _)
  calc
    _ ≤ |covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
          (Fin.cons W (Fin.cons U (fun i => Z (Fin.castAdd 4 i)))) x *
          unitRoundTensor (fun j => Z (Fin.natAdd 4 j)) x| +
        |unitRoundTensor (fun i => Z (Fin.castAdd 4 i)) x *
          covariantTensorDerivative cov (covariantTensorDerivative cov (curvatureTensor cov htor))
            (Fin.cons W (Fin.cons U (fun j => Z (Fin.natAdd 4 j)))) x| := abs_sub _ _
    _ ≤ C * 2 + 2 * C := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact (abs_nonneg _).trans h1
    _ = 4 * C := by ring

end Normal

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
