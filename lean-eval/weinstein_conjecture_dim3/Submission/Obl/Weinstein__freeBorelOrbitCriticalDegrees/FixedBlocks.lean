-- From this LOT tree, o064/x0166 at 150d5db, FixedBlocks.lean.
-- Adapted from this LOT tree, o060/x0158 at 1236e5e, FixedBlocks.lean.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The Hessian at a fixed point of the sign action on a direct sum -/

noncomputable section
namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks

open Function
open scoped ContDiff

variable {R Z V U : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

abbrev Hess (f : V → ℝ) (x : V) := fderiv ℝ (fderiv ℝ f) x

private def pre (L : U →L[ℝ] V) := (ContinuousLinearMap.compL ℝ U V ℝ).flip L

/-- Restriction in both slots of a continuous bilinear form. -/
def restrict (L : U →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ) : U →L[ℝ] U →L[ℝ] ℝ :=
  (pre L).comp (B.comp L)

/-- The first and second derivatives along an affine subspace. -/
theorem hessian_affine (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (L : U →L[ℝ] V) (b : V) (u : U) :
    Hess (fun y => f (b + L y)) u = restrict L (Hess f (b + L u)) := by
  have ha (y : U) : HasFDerivAt (fun z => b + L z) L y := L.hasFDerivAt.const_add b
  have h (y : U) : fderiv ℝ (fun z => f (b + L z)) y = pre L (fderiv ℝ f (b + L y)) :=
    (((hf.differentiable (by simp) _).hasFDerivAt).comp y (ha y)).fderiv
  change fderiv ℝ _ u = _
  rw [funext h]
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (b + L u)).hasFDerivAt
  exact ((pre L).hasFDerivAt.comp u (hd.comp u (ha u))).fderiv

private def reflect : (R × Z) →L[ℝ] R × Z :=
  (ContinuousLinearMap.fst ℝ R Z).prod (-(ContinuousLinearMap.snd ℝ R Z))

/-- At a point fixed by sign reversal, the derivative vanishes on the normal
space, so criticality is characterized by the restriction to the real factor. -/
theorem fixed_derivative (f : R × Z → ℝ) (hf : ContDiff ℝ ∞ f)
    (even : ∀ x : R × Z, f (x.1,-x.2) = f x) (u : R) :
    fderiv ℝ f (u,0) = 0 ↔ fderiv ℝ (fun y => f (y,0)) u = 0 := by
  let d := fderiv ℝ f (u,0)
  let L := ContinuousLinearMap.inl ℝ R Z
  have hd := (hf.differentiable (by simp) (u,0)).hasFDerivAt
  have hL : fderiv ℝ (fun y => f (y,0)) u = d.comp L := (hd.comp u L.hasFDerivAt).fderiv
  rw [hL]
  refine ⟨fun h => by change d = 0 at h; rw [h]; rfl, fun h => ?_⟩
  have ei : (fun y : R × Z => f (reflect y)) = f := funext even
  have fixed : reflect (u,(0:Z)) = (u,0) := by simp [reflect]
  have hh := ((hf.differentiable (by simp) (reflect (u,(0:Z)))).hasFDerivAt.comp (u,0)
    (reflect (R := R) (Z := Z)).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f (reflect y)) (u,0) = _ at hh
  rw [ei,fixed] at hh
  apply ContinuousLinearMap.ext
  intro v
  change d v = 0
  obtain ⟨a,z⟩ := v
  have hreal : d (a,0) = 0 := DFunLike.congr_fun h a
  have hh' := DFunLike.congr_fun hh ((0:R),z)
  change d (0,z) = d (0,-z) at hh'
  have neg : ((0:R),-z) = -((0:R),z) := by simp
  rw [neg,map_neg] at hh'
  have sum : (a,z) = (a,0)+(0,z) := by simp
  rw [sum, map_add, hreal]
  linarith

/-- At a fixed point the Hessian is the direct sum of the Hessians on the
real and normal slices. -/
theorem split_fixed (f : R × Z → ℝ) (hf : ContDiff ℝ ∞ f)
    (even : ∀ x : R × Z, f (x.1,-x.2) = f x) (u : R) (v w : R × Z) :
    Hess f (u,0) v w = Hess (fun y => f (y,0)) u v.1 w.1 + Hess (fun z => f (u,z)) 0 v.2 w.2 := by
  let H := Hess f (u,0)
  let L := ContinuousLinearMap.inl ℝ R Z
  let N := ContinuousLinearMap.inr ℝ R Z
  have realEq : Hess (fun y => f (y,0)) u = restrict L H := by
    simpa [L,H] using hessian_affine f hf L 0 u
  have normalEq : Hess (fun z => f (u,z)) 0 = restrict N H := by
    simpa [N,H] using hessian_affine f hf N (u,0) 0
  have Href : H = restrict (reflect (R := R) (Z := Z)) H := by
    have eq : (fun y : R × Z => f (0 + reflect y)) = f := funext fun y => (congrArg f (zero_add _)).trans (even y)
    have h := hessian_affine f hf reflect 0 (u,(0:Z))
    rw [eq] at h
    simpa [H,reflect] using h
  have cross (a : R) (z : Z) : H (a,0) (0,z) = 0 := by
    have h := congrArg (fun B : (R × Z) →L[ℝ] (R × Z) →L[ℝ] ℝ => B (a,0) (0,z)) Href
    change H (a,0) (0,z) = H (a,-(0:Z)) (0,-z) at h
    have neg : ((0:R),-z) = -((0:R),z) := by simp
    rw [neg_zero,neg,map_neg] at h
    linarith
  have symm := hf.contDiffAt.isSymmSndFDerivAt (x := (u,(0:Z))) (by simp)
  have flip (a : R) (z : Z) : H (0,z) (a,0) = 0 := (symm _ _).trans (cross a z)
  rw [realEq,normalEq]
  change H v w = H (v.1,0) (w.1,0) + H (0,v.2) (0,w.2)
  conv_lhs =>
    rw [show v = (v.1,0)+(0,v.2) by simp, show w = (w.1,0)+(0,w.2) by simp]
  simp only [map_add,add_apply,cross,flip,zero_add,add_zero]

/-- A linear symmetry of the potential preserves the Hessian at the origin. -/
theorem invariant_zero (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (L : V →L[ℝ] V)
    (same : ∀ x, f (L x) = f x) (x y : V) : Hess f 0 (L x) (L y) = Hess f 0 x y := by
  have eq : (fun z => f (0 + L z)) = f := funext fun v => (congrArg f (zero_add _)).trans (same v)
  have h := hessian_affine f hf L 0 0
  rw [eq,map_zero,add_zero] at h
  exact congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ => B x y) h.symm

/-- The two coordinate restrictions determine nonsingularity of the full
Hessian at a fixed field. The mixed entries vanish by sign reversal. -/
theorem injective_fixed (f : R × Z → ℝ) (hf : ContDiff ℝ ∞ f)
    (even : ∀ x : R × Z, f (x.1,-x.2) = f x) (u : R)
    (realBlock : Injective (Hess (fun y => f (y,0)) u))
    (normalBlock : Injective (Hess (fun z => f (u,z)) 0)) :
    Injective (Hess f (u,0)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,z⟩ hk
  have eval (w : R × Z) := DFunLike.congr_fun hk w
  have a0 : a = 0 := by
    apply realBlock
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro w
    simpa only [split_fixed f hf even u, map_zero,add_zero,zero_apply] using eval (w,0)
  have z0 : z = 0 := by
    apply normalBlock
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro w
    simpa only [split_fixed f hf even u, map_zero,zero_add,zero_apply] using eval (0,w)
  exact Prod.ext a0 z0

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
