-- Adapted from this LOT tree, o070/x0171 at deb4397, StabilizedIndex.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, StabilizedIndex.lean.
import Submission.Lib.FiniteMorseApproximation.Family
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! The frozen finite-dimensional index and a positive real stabilization. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StabilizedIndex

open Module QuadraticForm
open Submission.Lib.FiniteMorseApproximation
open scoped Topology ContDiff

variable {b c : ℕ}

/-- The index used in the family is the negative signature of its Hessian. -/
theorem index_eq_signature (f : State b c → ℝ) (x : State b c)
    (Q : QuadraticForm ℝ (State b c)) (hQ : ∀ v, fderiv ℝ (fderiv ℝ f) x v v = Q v) :
    index f x = sigNeg Q := by
  have h := sigNeg_isGreatest Q
  have eqn : {n | ∃ W : Submodule ℝ (State b c), finrank ℝ W = n ∧
      ∀ v ∈ W, v ≠ 0 → fderiv ℝ (fderiv ℝ f) x v v < 0} =
      {n | ∃ W : Submodule ℝ (State b c), finrank ℝ W = n ∧ ((-Q).restrict W).PosDef} := by
    ext n
    constructor
    · rintro ⟨W,r,h⟩
      refine ⟨W,r,fun v hv => ?_⟩
      change 0 < -Q v.val
      have neg := h v.val v.property (fun he => hv (Subtype.ext he))
      rwa [hQ,← neg_pos] at neg
    · rintro ⟨W,r,h⟩
      refine ⟨W,r,fun v hv hne => ?_⟩
      have neg := h (⟨v,hv⟩ : W) (fun he => hne (congrArg Subtype.val he))
      change 0 < -Q v at neg
      rwa [hQ,← neg_pos]
  unfold index
  rw [eqn]
  exact h.csSup_eq

/-- Projection away from a nonnegative summand preserves injectivity on
every strictly negative subspace. -/
theorem signature_le {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y] {Q : QuadraticForm ℝ X}
    {T : QuadraticForm ℝ Y} (p : Y →ₗ[ℝ] X) (hp : ∀ y, Q (p y) ≤ T y) :
    sigNeg T ≤ sigNeg Q := by
  obtain ⟨W,hr,hW⟩ := exists_finrank_eq_sigNeg_and_negDef T
  let l := p.comp W.subtype
  have neg (w : W) (hw : w ≠ 0) : Q (l w) < 0 := by
    have hn := hW w hw
    change 0 < -T w.val at hn
    exact (hp w.val).trans_lt (neg_pos.mp hn)
  have inj : Function.Injective l := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro v hv
    by_contra ne
    simpa [hv] using neg v ne))
  have defR : ((-Q).restrict l.range).PosDef := by
    intro x hx
    obtain ⟨v,hv⟩ := x.property
    have vn : v ≠ 0 := fun he => hx (Subtype.ext (by rw [← hv,he,map_zero]; rfl))
    change 0 < -Q x.val
    rw [← hv]
    exact neg_pos.mpr (neg v vn)
  have rank := le_sigNeg_of_negDef Q defR
  rwa [LinearMap.finrank_range_of_inj inj,hr] at rank

/-- A nonnegative quadratic added in independent coordinates contributes
zero to the finite negative index, including when the old Hessian is singular. -/
theorem signature_stabilized {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y] {Q : QuadraticForm ℝ X}
    {T : QuadraticForm ℝ Y} (p : Y →ₗ[ℝ] X) (i : X →ₗ[ℝ] Y)
    (hp : ∀ y, Q (p y) ≤ T y) (hi : ∀ x, T (i x) = Q x) :
    sigNeg T = sigNeg Q :=
  le_antisymm (signature_le p hp) (signature_le i (fun x => (hi x).le))

/-- Split off the first real coordinate, preserving all of the weight-one
complex coordinates of the circle representation. -/
def split (b c : ℕ) : State (b+1) c ≃L[ℝ] ℝ × State b c :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1 0,(fun j => x.1 j.succ,x.2))
      invFun := fun y => (Fin.cons y.1 y.2.1,y.2.2)
      left_inv := by
        rintro ⟨v,z⟩
        exact Prod.ext (funext (Fin.cases rfl (fun _ => rfl))) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem split_phase (x : State (b+1) c) :
    split b c (phase x) = (0,phase (split b c x).2) := rfl

@[simp] theorem split_rotate (w : ℂ) (x : State (b+1) c) :
    split b c (rotate w x) = ((split b c x).1,rotate w (split b c x).2) := rfl

def hessianForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (x : X) : QuadraticForm ℝ X :=
  (fderiv ℝ (fderiv ℝ f) x).toBilinForm.toQuadraticMap

/-- The frozen indices coincide when the new real coordinate has
nonnegative Hessian and is uncoupled to second order. -/
theorem same_index {F : State (b+1) c → ℝ} {f : State b c → ℝ} (x : State (b+1) c)
    {a : ℝ} (ha : 0 ≤ a)
    (diagonal : ∀ v, fderiv ℝ (fderiv ℝ F) x v v =
      fderiv ℝ (fderiv ℝ f) (split b c x).2 (split b c v).2 (split b c v).2 +
        a*(split b c v).1^2) :
    index F x = index f (split b c x).2 := by
  let e := split b c
  let p := (LinearMap.snd ℝ ℝ (State b c)).comp e.toLinearEquiv.toLinearMap
  let i := e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ ℝ (State b c))
  rw [index_eq_signature F x (hessianForm F x) (fun _ => rfl),
      index_eq_signature f (split b c x).2 (hessianForm f (e x).2) (fun _ => rfl)]
  apply signature_stabilized p i
  · intro y
    change fderiv ℝ (fderiv ℝ f) (e x).2 (e y).2 (e y).2 ≤ fderiv ℝ (fderiv ℝ F) x y y
    rw [diagonal]
    exact le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))
  · intro y
    have eqn : e (i y) = (0,y) := e.apply_symm_apply _
    change fderiv ℝ (fderiv ℝ F) x (i y) (i y) = fderiv ℝ (fderiv ℝ f) (e x).2 y y
    rw [diagonal]
    change fderiv ℝ (fderiv ℝ f) (e x).2 (e (i y)).2 (e (i y)).2 + a*(e (i y)).1^2 = _
    simp [eqn]

theorem split_span (x v : State (b+1) c) :
    v ∈ Submodule.span ℝ {phase x} ↔ (split b c v).1 = 0 ∧
      (split b c v).2 ∈ Submodule.span ℝ {phase (split b c x).2} := by
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t,rfl⟩
    simp only [map_smul,split_phase,Prod.smul_fst,smul_zero,Prod.smul_snd,true_and]
    exact ⟨t,rfl⟩
  · rintro ⟨h,⟨t,ht⟩⟩
    refine ⟨t,(split b c).injective ?_⟩
    rw [map_smul,split_phase]
    exact Prod.ext (by simp [h]) ht

/-- An uncoupled strictly positive real direction introduces no new radical.
This works for fixed points as well as free critical circles. -/
theorem regular_stabilized {F : State (b+1) c → ℝ} {f : State b c → ℝ} (x : State (b+1) c)
    {a : ℝ} (ha : a ≠ 0)
    (blocks : ∀ v w, fderiv ℝ (fderiv ℝ F) x v w =
      fderiv ℝ (fderiv ℝ f) (split b c x).2 (split b c v).2 (split b c w).2 +
        a*(split b c v).1*(split b c w).1)
    (regular : regularOrbit f (split b c x).2) : regularOrbit F x := by
  intro v
  rw [split_span]
  constructor
  · intro zero
    have evaluate (w : ℝ × State b c) :
        fderiv ℝ (fderiv ℝ f) (split b c x).2 (split b c v).2 w.2 + a*(split b c v).1*w.1 = 0 := by
      have eqn := blocks v ((split b c).symm w)
      simpa [zero] using eqn.symm
    have hs : (split b c v).1 = 0 := (mul_eq_zero.mp (by simpa using evaluate (1,0))).resolve_left ha
    refine ⟨hs,(regular _).mp ?_⟩
    apply ContinuousLinearMap.ext
    intro w
    simpa using evaluate (0,w)
  · rintro ⟨hs,hv⟩
    have hz := (regular _).mpr hv
    apply ContinuousLinearMap.ext
    intro w
    simp [blocks,hs,hz]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StabilizedIndex
