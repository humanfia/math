import Submission.Lib.ContactMonopole
import Submission.Lib.ReebFlow.Contact

namespace Submission.Obl.Weinstein__smallCurvaturePrimitive

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Bundle Set Filter Metric VectorField
open scoped Topology Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ, BoxSpace)

def pullOne (I : ModelWithCorners ℝ E H) (e : BoxSpace → M)
    (P : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (p : BoxSpace) : BoxSpace →L[ℝ] ℝ :=
  (P (e p)).comp (mfderiv IB I e p)

theorem pullOne_smoothAt (P : OneForm I (M := M)) {e : BoxSpace → M} {p : BoxSpace}
    (he : ContMDiffAt IB I ∞ e p) : ContDiffAt ℝ ∞ (pullOne I e P) p := by
  have hs := (contMDiffAt_hom_bundle (F₁ := E) (E₁ := TangentSpace I)
    (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) _).mp ((P.contMDiff (e p)).comp p he)
  have hd := he.mfderiv_const (m := ∞) (by simp)
  apply (hs.2.clm_comp hd).contDiffAt.congr_of_eventuallyEq
  have hn := he.continuousAt
    ((trivializationAt E (TangentSpace I) (e p)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' _))
  filter_upwards [hn] with y hy
  apply ContinuousLinearMap.ext
  intro v
  change e y ∈ (trivializationAt E (TangentSpace I) (e p)).baseSet at hy
  simp [pullOne, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    Trivialization.symmL_apply _ hy, Trivialization.coe_linearMapAt_of_mem _ hy,
    Trivialization.symm_apply_apply_mk _ hy]
  rfl 

theorem box_ball : box = ball (0 : BoxSpace) 1 := by
  rw [← Prod.mk_zero_zero (M := ℝ) (N := ℂ), ← ball_prod_same]
  simp [box, Real.ball_eq_Ioo]

theorem box_open : IsOpen box := box_ball ▸ isOpen_ball

theorem box_in_double : box ⊆ closedBall (0 : BoxSpace) 2 := by
  rw [box_ball]
  exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem chart_inverse_derivatives {e : OpenPartialHomeomorph BoxSpace M} {p : BoxSpace}
    (hp : p ∈ e.source) (he : ContMDiffAt IB I ∞ e p)
    (hf : ContMDiffAt I IB ∞ e.symm (e p)) :
    let D := mfderiv IB I e p
    let D' := mfderiv I IB e.symm (e p)
    D.comp D' = ContinuousLinearMap.id ℝ _ ∧ D'.comp D = ContinuousLinearMap.id ℝ _ := by
  dsimp only
  have h₁ : (e.symm ∘ e) =ᶠ[𝓝 p] id := e.eventually_left_inverse hp
  have h₂ : (e ∘ e.symm) =ᶠ[𝓝 (e p)] id :=
    e.symm.eventually_left_inverse (e.map_source hp)
  have hd := he.mdifferentiableAt (by simp)
  have hd' := hf.mdifferentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · have hg : MDifferentiableAt IB I e (e.symm (e p)) := by rwa [e.left_inv hp]
    have hcomp := mfderiv_comp (I := I) (I' := IB) (I'' := I) (e p) hg hd'
    change mfderiv I I (e ∘ e.symm) (e p) = (mfderiv IB I e (e.symm (e p)) : BoxSpace →L[ℝ] E).comp
      (mfderiv I IB e.symm (e p)) at hcomp
    rw [e.left_inv hp] at hcomp
    rw [← hcomp, h₂.mfderiv_eq, mfderiv_id]
    rfl
  · rw [← mfderiv_comp p hd' hd, h₁.mfderiv_eq, mfderiv_id]
    rfl

variable {e : OpenPartialHomeomorph BoxSpace M}

theorem chart_invertible (he : SmoothChart I e) {p : BoxSpace} (hp : p ∈ box) :
    (mfderiv IB I e p).IsInvertible := by
  obtain ⟨h₁,h₂,h₃⟩ := he p (box_in_double hp)
  obtain ⟨h,h'⟩ := chart_inverse_derivatives h₁ h₂ h₃
  exact .of_inverse h h'

def directional (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  mfderiv I 𝓘(ℝ) f x v

/-- Coordinate expression for the intrinsic exterior derivative evaluated on two fields. -/
theorem coordinate_bracket (he : SmoothChart I e) (P : OneForm I (M := M))
    (X Y : SmoothVectorField I (M := M)) {p : BoxSpace} (hp : p ∈ box) :
    curv (pullOne I e P) p (mpullback IB I e X p) (mpullback IB I e Y p) =
      directional I (fun y ↦ P y (Y y)) (e p) (X (e p)) -
      directional I (fun y ↦ P y (X y)) (e p) (Y (e p)) -
      P (e p) (mlieBracket I X Y (e p)) := by
  let D := mfderiv IB I e p
  let A := pullOne I e P
  let W (Z : SmoothVectorField I (M := M)) : BoxSpace → BoxSpace := mpullback IB I e Z
  have isInv := chart_invertible he hp
  have hs := (he p (box_in_double hp)).2.1
  have hA := (pullOne_smoothAt P hs).differentiableAt (by simp)
  have hW (Z : SmoothVectorField I (M := M)) : DifferentiableAt ℝ (W Z) p :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mp
      ((Z.contMDiff (e p)).mpullback_vectorField_preimage hs isInv (by simp))).differentiableAt (by simp)
  have hcancel {y : BoxSpace} (hy : y ∈ box) (v : TangentSpace I (e y)) :
      mfderiv IB I e y ((mfderiv IB I e y).inverse v) = v :=
    ((chart_invertible he hy).inverse_apply_eq.mp rfl).symm
  have hpair (Z : SmoothVectorField I (M := M)) (v : BoxSpace) :
      directional I (fun y ↦ P y (Z y)) (e p) (D v) =
        A p (fderiv ℝ (W Z) p v) + fderiv ℝ A p v (W Z p) := by
    let f := fun y ↦ P y (Z y)
    have hg : (fun y ↦ A y (W Z y)) =ᶠ[𝓝 p] f ∘ e :=
      Filter.mem_of_superset (box_open.mem_nhds hp) fun y hy ↦ congrArg (P (e y)) (hcancel hy (Z (e y)))
    have hc := mfderiv_comp (I := IB) (I' := I) (I'' := 𝓘(ℝ)) p
      ((Submission.Lib.ReebFlow.contMDiff_oneForm_apply P Z (e p)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    change mfderiv I 𝓘(ℝ) f (e p) (D v) = _
    calc
      _ = fderiv ℝ (f ∘ e) p v := congrArg (fun L : BoxSpace →L[ℝ] ℝ ↦ L v)
        (show fderiv ℝ (f ∘ e) p = _ from mfderiv_eq_fderiv.symm.trans hc).symm
      _ = _ := by rw [← hg.fderiv_eq, fderiv_clm_apply hA (hW Z)]; rfl
  have hm : minSmoothness ℝ 2 = 2 := by simp
  let : IsManifold I (minSmoothness ℝ 2) M := by rw [hm]; infer_instance
  have hb := mpullback_mlieBracket (I := IB) X.mdifferentiableAt Y.mdifferentiableAt hs
    (by rw [hm]; simp)
  rw [← mlieBracketWithin_univ (I := IB), mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ] at hb
  have hbr : P (e p) (mlieBracket I X Y (e p)) =
      A p (fderiv ℝ (W Y) p (W X p) - fderiv ℝ (W X) p (W Y p)) := by
    calc
      _ = A p (mpullback IB I e (mlieBracket I X Y) p) :=
        congrArg (P (e p)) (hcancel hp _).symm
      _ = _ := congrArg (A p) hb
  change curv A p (W X p) (W Y p) = _
  have hpY := hpair Y (W X p)
  have hpX := hpair X (W Y p)
  change directional I _ _ (mfderiv IB I e p ((mfderiv IB I e p).inverse (X (e p)))) = _ at hpY
  change directional I _ _ (mfderiv IB I e p ((mfderiv IB I e p).inverse (Y (e p)))) = _ at hpX
  rw [hcancel hp] at hpY hpX
  rw [hpY, hpX, hbr, map_sub]
  unfold curv
  abel

variable [T2Space M]

theorem chart_curvature (he : SmoothChart I e) {P : OneForm I (M := M)}
    {F : TwoForm I (M := M)} (h : IsExteriorDerivative I P F) {p : BoxSpace} (hp : p ∈ box)
    (v w : BoxSpace) :
    curv (pullOne I e P) p v w =
      F (e p) (mfderiv IB I e p v) (mfderiv IB I e p w) := by
  obtain ⟨X,hX⟩ := Submission.Lib.ReebFlow.exists_smoothVectorField_apply_eq (I := I)
    (x := e p) (mfderiv IB I e p v)
  obtain ⟨Y,hY⟩ := Submission.Lib.ReebFlow.exists_smoothVectorField_apply_eq (I := I)
    (x := e p) (mfderiv IB I e p w)
  have hv : mpullback IB I e X p = v := (chart_invertible he hp).inverse_apply_eq.mpr hX
  have hw : mpullback IB I e Y p = w := (chart_invertible he hp).inverse_apply_eq.mpr hY
  calc
    _ = _ := (congrArg₂ (curv (pullOne I e P) p) hv hw).symm
    _ = _ := coordinate_bracket he P X Y hp
    _ = F (e p) (X (e p)) (Y (e p)) := (h X Y (e p)).symm
    _ = _ := by rw [hX, hY]

end
end Submission.Obl.Weinstein__smallCurvaturePrimitive
