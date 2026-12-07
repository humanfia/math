import Mathlib
import Submission.OrbitFrameClassTransportExistence
import Submission.IntrinsicOrbitParam

/-!
# Transport of the orbit frame class along an ambient isotopy

`SmoothAmbientIsotopy.pullback` moves a framed presentation `X` by the
endpoint ambient diffeomorphism `Φ₁ = Φ.forward 1`: the pulled back defining
map is `X.g ∘ Φ.inverse 1`, its fiber is `Φ₁ '' X.fiber`, and each flow orbit
of `X` is carried onto a flow orbit of the pullback.

This file proves that the `ZMod 2` orbit frame class is *unchanged* by that
move, which is the `isotopy` field of
`BridgeEntryStandardTarget.OrbitFrameClassTransportCorrected`.

The argument is a deformation through the whole isotopy.  For `s ∈ [0,1]` the
intermediate presentation `Φ.pullbackI X s` has defining map
`X.g ∘ Φ.inverse s` (`pullbackI`), and

`M (s, u) = rowsMatrix (frameAt (Φ.pullbackI X s) (Φ.forward s (γ u)))`

is a homotopy of raw row frames along a closed curve `γ` in `X.fiber`, running
from the raw frame of `X` along `γ` (at `s = 0`, where `Φ.inverse 0 = id` and
`Φ.forward 0 = id`) to the raw frame of `Φ.pullback X` along `Φ₁ ∘ γ` (at
`s = 1`).  Every matrix in the family has positive determinant, because
`Φ.forward s (γ u)` lies in the fiber of `Φ.pullbackI X s`, so
`loopClassZ2_positiveMatrixHomotopy_congr` applies.

The only genuinely new analytic ingredient is joint continuity of
`(s, x) ↦ frameAt (Φ.pullbackI X s) x`, i.e. of
`(s, x) ↦ fderiv ℝ (X.g ∘ Φ.inverse s) x`.  It is supplied by
`Mathlib`'s `ContDiff.fderiv` applied to the jointly smooth family
`(q, y) ↦ X.g (Φ.inverse q.1 y)` (`contDiff_famFDeriv`), from which the
component gradients (`contDiff_famGradVec`) and the kernel field
(`contDiff_famKerCross`) inherit joint smoothness.  Along a curve the kernel
field is assembled from the gradients through `continuous_crossVec`, which
keeps the elaborator from unfolding `kerCross` during unification.

Finally the class computed along the transported curve is identified with the
intrinsic orbit class of the pullback by
`SimpleClosedOrbitParam.paramFrameClass_eq_fundamental`: *any* simple closed
parametrization of an orbit computes its class, so the reparametrization
induced by `Φ₁` costs nothing.

Main results: `SmoothAmbientIsotopy.orbitFrameClass_pullback` and
`BridgeEntryStandardTarget.orbitFrameClassTransportCorrected`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace unitInterval

namespace Submission

/-- The intrinsic frame depends on a presentation only through its defining
map. -/
theorem frameAt_congr_g {n : ℕ} {Y Z : FramedLevelSet n} (h : Y.g = Z.g)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : frameAt Y x = frameAt Z x := by
  simp only [frameAt, h]

/-- The generalized cross product is continuous. -/
theorem continuous_crossVec (n : ℕ) :
    Continuous fun w : Fin n → EuclideanSpace ℝ (Fin (n + 1)) => crossVec w :=
  (contDiff_crossVec_comp
    (v := fun (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) => w j)
    (fun j => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin (n + 1))) j).contDiff)).continuous

namespace SmoothAmbientIsotopy

variable {n : ℕ} (A : SmoothAmbientIsotopy n) (X : FramedLevelSet n)

/-! ## The intermediate pullbacks -/

theorem mem_Icc_coe (s : I) : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨unitInterval.nonneg s, unitInterval.le_one s⟩

/-- The presentation pulled back through the ambient diffeomorphism at time
`s`.  At `s = 1` this is `SmoothAmbientIsotopy.pullback`. -/
def pullbackI (s : I) : FramedLevelSet n where
  g x := X.g (A.inverse (s : ℝ) x)
  smooth := X.smooth.comp (A.contDiff_inverse_slice (s : ℝ))
  fiber_bounded := by
    have hcompact : IsCompact (A.forward (s : ℝ) '' X.fiber) :=
      X.isCompact_fiber.image (A.contDiff_forward_slice (s : ℝ)).continuous
    apply hcompact.isBounded.subset
    intro x hx
    have hxin : A.inverse (s : ℝ) x ∈ X.fiber := hx
    exact ⟨A.inverse (s : ℝ) x, hxin, A.right_inv (s : ℝ) (mem_Icc_coe s) x⟩
  regular := by
    intro x hx
    have hX : Function.Surjective (fderiv ℝ X.g (A.inverse (s : ℝ) x)) :=
      X.regular _ hx
    have hA : Function.Surjective (fderiv ℝ (A.inverse (s : ℝ)) x) :=
      A.inverse_fderiv_surjective (s : ℝ) (mem_Icc_coe s) x
    have hchain : fderiv ℝ (fun y => X.g (A.inverse (s : ℝ) y)) x =
        (fderiv ℝ X.g (A.inverse (s : ℝ) x)).comp
          (fderiv ℝ (A.inverse (s : ℝ)) x) :=
      ((X.smooth.differentiable (by simp) _).hasFDerivAt.comp x
        ((A.contDiff_inverse_slice (s : ℝ)).differentiable (by simp)
          x).hasFDerivAt).fderiv
    rw [hchain]
    exact hX.comp hA

@[simp] theorem pullbackI_g (s : I) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (A.pullbackI X s).g x = X.g (A.inverse (s : ℝ) x) := rfl

theorem pullbackI_g_fun (s : I) :
    (A.pullbackI X s).g = fun x => X.g (A.inverse (s : ℝ) x) := rfl

theorem pullbackI_one_g : (A.pullbackI X 1).g = (A.pullback X).g := rfl

theorem pullbackI_zero_g : (A.pullbackI X 0).g = X.g := by
  funext x
  exact congrArg X.g (A.inverse_zero x)

theorem forward_mem_pullbackI_fiber (s : I)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ X.fiber) :
    A.forward (s : ℝ) y ∈ (A.pullbackI X s).fiber := by
  show X.g (A.inverse (s : ℝ) (A.forward (s : ℝ) y)) = 0
  rw [A.left_inv (s : ℝ) (mem_Icc_coe s) y]
  exact hy

theorem forward_mem_pullbackI_regularSet (s : I)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ X.fiber) :
    A.forward (s : ℝ) y ∈ regularSet (A.pullbackI X s).g :=
  (A.pullbackI X s).fiber_subset_regularSet (A.forward_mem_pullbackI_fiber X s hy)

theorem mapsTo_forward_pullback_fiber :
    Set.MapsTo (A.forward 1) X.fiber (A.pullback X).fiber := by
  intro y hy
  show X.g (A.inverse 1 (A.forward 1 y)) = 0
  rw [A.left_inv 1 ⟨zero_le_one, le_rfl⟩ y]
  exact hy

theorem forward_one_injective : Function.Injective (A.forward 1) :=
  (A.left_inv 1 ⟨zero_le_one, le_rfl⟩).injective

/-! ## Joint smoothness of the pullback family -/

theorem contDiff_famUncurry :
    ContDiff ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin (n + 1))) ×
        EuclideanSpace ℝ (Fin (n + 1)) => X.g (A.inverse p.1.1 p.2)) :=
  X.smooth.comp (A.inverse_smooth.comp
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))

/-- **Joint smoothness of the spatial differential of the pullback family.** -/
theorem contDiff_famFDeriv :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      fderiv ℝ (fun y => X.g (A.inverse q.1 y)) q.2) :=
  ContDiff.fderiv
    (f := fun (q : ℝ × EuclideanSpace ℝ (Fin (n + 1)))
      (y : EuclideanSpace ℝ (Fin (n + 1))) => X.g (A.inverse q.1 y))
    (g := fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => q.2)
    (A.contDiff_famUncurry X) contDiff_snd (by simp)

theorem contDiff_famGradVec (j : Fin n) :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      gradVec (fun y => X.g (A.inverse q.1 y)) j q.2) := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
        (EuclideanSpace.proj j).comp
          (fderiv ℝ (fun y => X.g (A.inverse q.1 y)) q.2)) =
      fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin n)) ℝ (EuclideanSpace.proj j))
          (fderiv ℝ (fun y => X.g (A.inverse q.1 y)) q.2) := rfl
  have hstep : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      (EuclideanSpace.proj j).comp
        (fderiv ℝ (fun y => X.g (A.inverse q.1 y)) q.2)) := by
    rw [heq]
    exact (ContinuousLinearMap.contDiff _).comp (A.contDiff_famFDeriv X)
  exact (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin (n + 1)))).symm.contDiff.comp hstep

theorem contDiff_famKerCross :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      kerCross (fun y => X.g (A.inverse q.1 y)) q.2) :=
  contDiff_crossVec_comp fun j => A.contDiff_famGradVec X j

/-! ## Joint continuity of the frame of the pullback family -/

section Curves

variable {T : Type*} [TopologicalSpace T] {sf : T → I}
  {γ : T → EuclideanSpace ℝ (Fin (n + 1))}

theorem continuous_pullbackI_gradVec (hsf : Continuous sf) (hγ : Continuous γ)
    (j : Fin n) :
    Continuous fun t => gradVec (A.pullbackI X (sf t)).g j (γ t) := by
  have hpair : Continuous fun t => (((sf t : ℝ)), γ t) :=
    (continuous_subtype_val.comp hsf).prodMk hγ
  simp only [A.pullbackI_g_fun X]
  exact (A.contDiff_famGradVec X j).continuous.comp' hpair

theorem continuous_pullbackI_kerCross (hsf : Continuous sf) (hγ : Continuous γ) :
    Continuous fun t => kerCross (A.pullbackI X (sf t)).g (γ t) :=
  (continuous_crossVec n).comp'
    (continuous_pi fun j => A.continuous_pullbackI_gradVec X hsf hγ j)

theorem continuous_pullbackI_tauField (hsf : Continuous sf) (hγ : Continuous γ)
    (hreg : ∀ t, γ t ∈ regularSet (A.pullbackI X (sf t)).g) :
    Continuous fun t => tauField (A.pullbackI X (sf t)).g (γ t) := by
  have hK : Continuous fun t => kerCross (A.pullbackI X (sf t)).g (γ t) :=
    A.continuous_pullbackI_kerCross X hsf hγ
  have hne : ∀ t, kerCross (A.pullbackI X (sf t)).g (γ t) ≠ 0 := fun t =>
    (kerCross_ne_zero_iff _ _).mpr (hreg t)
  have heq : (fun t => tauField (A.pullbackI X (sf t)).g (γ t)) =
      fun t => ‖kerCross (A.pullbackI X (sf t)).g (γ t)‖⁻¹ •
        kerCross (A.pullbackI X (sf t)).g (γ t) := rfl
  rw [heq]
  exact (hK.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hne t)).smul hK

theorem continuous_pullbackI_frameAt (hsf : Continuous sf) (hγ : Continuous γ)
    (hreg : ∀ t, γ t ∈ regularSet (A.pullbackI X (sf t)).g) (i : Fin (n + 1)) :
    Continuous fun t => frameAt (A.pullbackI X (sf t)) (γ t) i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · have heq : (fun t => frameAt (A.pullbackI X (sf t)) (γ t) 0) =
        fun t => tauField (A.pullbackI X (sf t)).g (γ t) := by
      funext t
      simp [frameAt]
    rw [heq]
    exact A.continuous_pullbackI_tauField X hsf hγ hreg
  · have heq : (fun t => frameAt (A.pullbackI X (sf t)) (γ t) k.succ) =
        fun t => gradVec (A.pullbackI X (sf t)).g k (γ t) := by
      funext t
      simp [frameAt]
    rw [heq]
    exact A.continuous_pullbackI_gradVec X hsf hγ k

theorem continuous_pullbackI_rowsMatrix (hsf : Continuous sf) (hγ : Continuous γ)
    (hreg : ∀ t, γ t ∈ regularSet (A.pullbackI X (sf t)).g) :
    Continuous fun t => rowsMatrix (frameAt (A.pullbackI X (sf t)) (γ t)) := by
  apply continuous_matrix
  intro i j
  exact (EuclideanSpace.proj j).continuous.comp
    (A.continuous_pullbackI_frameAt X hsf hγ hreg i)

end Curves

/-! ## The raw row-frame homotopy along the isotopy -/

section RawHomotopy

variable (γ : C(I, EuclideanSpace ℝ (Fin (n + 1))))

/-- The raw row frame of the time-`s` pullback along the transported curve. -/
def isotopyRawMatrix (s u : I) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  rowsMatrix (frameAt (A.pullbackI X s) (A.forward (s : ℝ) (γ u)))

theorem isotopyRawMatrix_det_pos (hγ : ∀ u : I, γ u ∈ X.fiber) (s u : I) :
    0 < (A.isotopyRawMatrix X γ s u).det :=
  det_rowsMatrix_frameAt_pos _ (A.forward_mem_pullbackI_regularSet X s (hγ u))

theorem isotopyRawMatrix_zero (u : I) :
    A.isotopyRawMatrix X γ 0 u = rowsMatrix (frameAt X (γ u)) := by
  show rowsMatrix (frameAt (A.pullbackI X 0) (A.forward (0 : ℝ) (γ u))) =
    rowsMatrix (frameAt X (γ u))
  rw [show A.forward (0 : ℝ) (γ u) = γ u from congrFun A.forward_zero (γ u),
    frameAt_congr_g (A.pullbackI_zero_g X)]

theorem isotopyRawMatrix_one (u : I) :
    A.isotopyRawMatrix X γ 1 u =
      rowsMatrix (frameAt (A.pullback X) (A.forward 1 (γ u))) := rfl

/-- The raw row-frame loop of the time-`s` pullback. -/
def isotopyRawLoop (hγ : ∀ u : I, γ u ∈ X.fiber) (s : I) :
    C(I, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) where
  toFun u := A.isotopyRawMatrix X γ s u
  continuous_toFun :=
    A.continuous_pullbackI_rowsMatrix X (sf := fun _ : I => s) continuous_const
      ((A.contDiff_forward_slice (s : ℝ)).continuous.comp γ.continuous)
      (fun u => A.forward_mem_pullbackI_regularSet X s (hγ u))

@[simp] theorem isotopyRawLoop_apply (hγ : ∀ u : I, γ u ∈ X.fiber) (s u : I) :
    A.isotopyRawLoop X γ hγ s u = A.isotopyRawMatrix X γ s u := rfl

theorem isotopyRawLoop_det_pos (hγ : ∀ u : I, γ u ∈ X.fiber) (s : I) (u : I) :
    0 < (A.isotopyRawLoop X γ hγ s u).det :=
  A.isotopyRawMatrix_det_pos X γ hγ s u

theorem isotopyRawLoop_closed (hγ : ∀ u : I, γ u ∈ X.fiber)
    (hcl : γ 0 = γ 1) (s : I) :
    A.isotopyRawLoop X γ hγ s 0 = A.isotopyRawLoop X γ hγ s 1 := by
  show A.isotopyRawMatrix X γ s 0 = A.isotopyRawMatrix X γ s 1
  unfold isotopyRawMatrix
  rw [hcl]

/-- The homotopy of raw row frames carried by the ambient isotopy. -/
def isotopyRawHomotopy (hγ : ∀ u : I, γ u ∈ X.fiber) :
    ContinuousMap.Homotopy (A.isotopyRawLoop X γ hγ 0)
      (A.isotopyRawLoop X γ hγ 1) where
  toContinuousMap :=
    { toFun := fun q : I × I => A.isotopyRawMatrix X γ q.1 q.2
      continuous_toFun :=
        A.continuous_pullbackI_rowsMatrix X (sf := fun q : I × I => q.1)
          continuous_fst
          (A.forward_smooth.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (γ.continuous.comp continuous_snd)))
          (fun q => A.forward_mem_pullbackI_regularSet X q.1 (hγ q.2)) }
  map_zero_left _ := rfl
  map_one_left _ := rfl

@[simp] theorem isotopyRawHomotopy_apply (hγ : ∀ u : I, γ u ∈ X.fiber)
    (q : I × I) :
    A.isotopyRawHomotopy X γ hγ q = A.isotopyRawMatrix X γ q.1 q.2 := rfl

/-- **The ambient isotopy does not change the stable class of the raw row
frame loop.** -/
theorem loopClassZ2_isotopyRawLoop (hγ : ∀ u : I, γ u ∈ X.fiber)
    (hcl : γ 0 = γ 1) :
    loopClassZ2 (positiveMatrixSOMap (A.isotopyRawLoop X γ hγ 0)
          (A.isotopyRawLoop_det_pos X γ hγ 0))
        (positiveMatrixSOMap_closed _ _
          (A.isotopyRawLoop_closed X γ hγ hcl 0)) =
      loopClassZ2 (positiveMatrixSOMap (A.isotopyRawLoop X γ hγ 1)
          (A.isotopyRawLoop_det_pos X γ hγ 1))
        (positiveMatrixSOMap_closed _ _
          (A.isotopyRawLoop_closed X γ hγ hcl 1)) := by
  refine loopClassZ2_positiveMatrixHomotopy_congr
    (A.isotopyRawHomotopy X γ hγ)
    (A.isotopyRawLoop_det_pos X γ hγ 0)
    (A.isotopyRawLoop_det_pos X γ hγ 1)
    (fun q => A.isotopyRawMatrix_det_pos X γ hγ q.1 q.2)
    (A.isotopyRawLoop_closed X γ hγ hcl 0)
    (A.isotopyRawLoop_closed X γ hγ hcl 1) ?_
  intro s
  show A.isotopyRawMatrix X γ s 0 = A.isotopyRawMatrix X γ s 1
  unfold isotopyRawMatrix
  rw [hcl]

end RawHomotopy

end SmoothAmbientIsotopy

/-! ## Transporting a simple closed orbit parametrization -/

namespace SmoothAmbientIsotopy

variable {n : ℕ} (A : SmoothAmbientIsotopy n)

/-- The image of a once-around parametrization of an orbit of `X` under the
endpoint ambient diffeomorphism is a once-around parametrization of an orbit
of the pullback. -/
def transportParam {X : FramedLevelSet n} {V : TamedField X}
    (U : TamedField (A.pullback X)) (P : SimpleClosedOrbitParam X V) :
    SimpleClosedOrbitParam (A.pullback X) U where
  p := A.forward 1 P.p
  hp := A.mapsTo_forward_pullback_fiber X P.hp
  curve :=
    { toFun := fun u => A.forward 1 (P.curve u)
      continuous_toFun :=
        (A.contDiff_forward_slice 1).continuous.comp P.curve.continuous }
  curve_zero := congrArg (A.forward 1) P.curve_zero
  curve_closed := congrArg (A.forward 1) P.curve_closed
  curve_mem_orbit := fun u =>
    V.mapsTo_orbit_of_continuous U (A.contDiff_forward_slice 1).continuous
      (A.mapsTo_forward_pullback_fiber X) P.hp (P.curve_mem_orbit u)
  curve_eq_cases := fun {_ _} huv => P.curve_eq_cases (A.forward_one_injective huv)

@[simp] theorem transportParam_curve {X : FramedLevelSet n} {V : TamedField X}
    (U : TamedField (A.pullback X)) (P : SimpleClosedOrbitParam X V) (u : I) :
    (A.transportParam U P).curve u = A.forward 1 (P.curve u) := rfl

@[simp] theorem transportParam_p {X : FramedLevelSet n} {V : TamedField X}
    (U : TamedField (A.pullback X)) (P : SimpleClosedOrbitParam X V) :
    (A.transportParam U P).p = A.forward 1 P.p := rfl

/-- **The transported parametrization has the same frame class.** -/
theorem loopClassZ2_transportParam {X : FramedLevelSet n} {V : TamedField X}
    (U : TamedField (A.pullback X)) (P : SimpleClosedOrbitParam X V) :
    loopClassZ2 (A.transportParam U P).paramFrameLoop
        (A.transportParam U P).paramFrameLoop_closed =
      loopClassZ2 P.paramFrameLoop P.paramFrameLoop_closed := by
  set γ : C(I, EuclideanSpace ℝ (Fin (n + 1))) :=
    { toFun := fun u => P.realCurve (u : ℝ)
      continuous_toFun := P.continuous_realCurve.comp continuous_subtype_val }
    with hγdef
  have hγfib : ∀ u : I, γ u ∈ X.fiber := fun u => P.realCurve_mem_fiber _
  have hγcl : γ 0 = γ 1 := by
    show P.realCurve (((0 : I) : ℝ)) = P.realCurve (((1 : I) : ℝ))
    rw [P.realCurve_coe 0, P.realCurve_coe 1]
    exact P.curve_closed
  have hzero : P.paramFrameLoop =
      positiveMatrixSOMap (A.isotopyRawLoop X γ hγfib 0)
        (A.isotopyRawLoop_det_pos X γ hγfib 0) := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    show rowsMatrix (InnerProductSpace.gramSchmidtNormed ℝ (frameAt X (P.realCurve (u : ℝ)))) =
      rowsMatrix (InnerProductSpace.gramSchmidtNormed ℝ
        (matrixRows (A.isotopyRawMatrix X γ 0 u)))
    rw [A.isotopyRawMatrix_zero X γ u]
    rfl
  have hone : (A.transportParam U P).paramFrameLoop =
      positiveMatrixSOMap (A.isotopyRawLoop X γ hγfib 1)
        (A.isotopyRawLoop_det_pos X γ hγfib 1) := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    rfl
  rw [loopClassZ2_congr_fun (A.transportParam U P).paramFrameLoop_closed
      (positiveMatrixSOMap_closed _ (A.isotopyRawLoop_det_pos X γ hγfib 1)
        (A.isotopyRawLoop_closed X γ hγfib hγcl 1)) hone,
    loopClassZ2_congr_fun P.paramFrameLoop_closed
      (positiveMatrixSOMap_closed _ (A.isotopyRawLoop_det_pos X γ hγfib 0)
        (A.isotopyRawLoop_closed X γ hγfib hγcl 0)) hzero]
  exact (A.loopClassZ2_isotopyRawLoop X γ hγfib hγcl).symm

/-! ## The orbit frame class is an ambient isotopy invariant -/

/-- **Pullback along an ambient isotopy preserves the orbit frame class.** -/
theorem orbitFrameClass_pullback {X : FramedLevelSet n} (V : TamedField X)
    (U : TamedField (A.pullback X)) (O : V.OrbitIndex) :
    ∃ O' : U.OrbitIndex, U.orbitFrameClass O' = V.orbitFrameClass O := by
  classical
  let P₁ : SimpleClosedOrbitParam (A.pullback X) U :=
    A.transportParam U (V.intrinsicSimpleClosedOrbitParam O)
  have hmemFinset : U.orbit P₁.p ∈ U.orbitFinset :=
    U.mem_orbitFinset.mpr ⟨P₁.p, P₁.hp, rfl⟩
  obtain ⟨O', hO'⟩ : ∃ O' : U.OrbitIndex,
      ((O' : U.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        U.orbit P₁.p :=
    ⟨⟨U.orbit P₁.p, hmemFinset⟩, rfl⟩
  refine ⟨O', ?_⟩
  have hclass : loopClassZ2 P₁.paramFrameLoop P₁.paramFrameLoop_closed =
      V.orbitFrameClass O := by
    rw [A.loopClassZ2_transportParam U (V.intrinsicSimpleClosedOrbitParam O)]
    exact V.intrinsicParamFrameClass O
  have hfund : U.fundamentalFrameClass P₁.hp = V.orbitFrameClass O := by
    rw [← P₁.paramFrameClass_eq_fundamental]
    exact hclass
  have hmem : U.orbitPoint O' ∈ U.orbit P₁.p := by
    rw [← hO', U.orbitPoint_orbit O']
    exact U.mem_orbit_self _
  have hbase := U.fundamentalFrameClass_eq_of_mem_orbit P₁.hp hmem
  show U.fundamentalFrameClass (U.orbitPoint_mem_fiber O') = _
  rw [show U.fundamentalFrameClass (U.orbitPoint_mem_fiber O') =
      U.fundamentalFrameClass (U.orbit_subset_fiber P₁.hp hmem) from rfl,
    hbase, hfund]

end SmoothAmbientIsotopy

/-! ## The corrected transport statement -/

namespace BridgeEntryStandardTarget

open ConcreteConfigurationConfigure

/-- The `isotopy` field of `OrbitFrameClassTransportCorrected`. -/
theorem orbitFrameClass_isotopyTransport (m : ℕ)
    (X : FramedLevelSet (m + 2)) (Phi : SmoothAmbientIsotopy (m + 2))
    (O : (field m : TamedField X).OrbitIndex) :
    ∃ O' : (field m : TamedField (Phi.pullback X)).OrbitIndex,
      (field m : TamedField (Phi.pullback X)).orbitFrameClass O' =
        (field m : TamedField X).orbitFrameClass O :=
  Phi.orbitFrameClass_pullback (field m) (field m) O

/-- **The corrected orbit frame class transport statement holds.** -/
theorem orbitFrameClassTransportCorrected (m : ℕ) (hm : 0 < m) :
    OrbitFrameClassTransportCorrected m :=
  orbitFrameClassTransportCorrected_of_isotopy m hm
    fun X Phi O => orbitFrameClass_isotopyTransport m X Phi O

end BridgeEntryStandardTarget

end Submission
