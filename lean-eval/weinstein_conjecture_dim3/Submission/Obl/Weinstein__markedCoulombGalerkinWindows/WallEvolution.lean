-- Adapted from this LOT tree, o070/x0171 at deb4397, WallEvolution.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, WallEvolution.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallMetric
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedRamps
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedDescent

/-! Cutoff complete ramp processes for the product metric and auxiliary wall. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall

open Set CoulombMetric RegularizedFlow
open scoped ContDiff Topology Gradient NNReal

variable {V G Z P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace P]
  {A R η : ℝ} (p : Transition A R η)

theorem smooth_gradient {m : V → ℝ} (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (∇ m) :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
    (hm.fderiv_right (m := ∞) (by simp))

theorem correction_gradient {f m : V → ℝ} {v r : V} (df : HasGradientAt f r v)
    (dm : DifferentiableAt ℝ m v) :
    HasGradientAt (fun y => f y + m y) (r+∇ m v) v := by
  rw [hasGradientAt_iff_hasFDerivAt,map_add,toDual_gradient]
  exact df.hasFDerivAt.add dm.hasFDerivAt

def liftedPhase (L : V →L[ℝ] G →L[ℝ] V) : Lifted V →L[ℝ] G →L[ℝ] Lifted V :=
  (((ContinuousLinearMap.compL ℝ G V (Lifted V)) includePhysical).comp L).comp (WithLp.sndL 2 ℝ ℝ V)

omit [FiniteDimensional ℝ V] [CompleteSpace G] in
@[simp] theorem liftedPhase_apply (L : V →L[ℝ] G →L[ℝ] V) (x : Lifted V) :
    liftedPhase L x = includePhysical.comp (L x.snd) := rfl

def field (L : V →L[ℝ] G →L[ℝ] V) (g : Z × V → V) (h : V → ℝ) (u : V → V) :
    Z × Lifted V → Lifted V :=
  downward (liftedPhase L) (fun z => liftedGradient p h z.2 (g (z.1,z.2.snd)) (u z.2.snd))

theorem smooth_field (L : V →L[ℝ] G →L[ℝ] V) {g : Z × V → V} {h : V → ℝ} {u : V → V}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (field p L g h u) := by
  apply smooth_downward
  let S := WithLp.fstL 2 ℝ ℝ V
  let T := WithLp.sndL 2 ℝ ℝ V
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V
  have hz := e.symm.contDiff (n := ∞)
  have hk := p.smooth
  have hd := (contDiff_infty_iff_deriv.mp p.smooth).2
  change ContDiff ℝ ∞ (fun z : Z × Lifted V => e.symm
    (-velocity A (p.k (h (T z.2))) (S z.2),
     g (z.1,T z.2) + ((S z.2+2)*deriv p.k (h (T z.2))) • u (T z.2)))
  unfold velocity
  fun_prop

/-- The actual augmented field has a complete family of two-time maps for
all compact continuous drivers, with its stated scalar and physical
equation on every prescribed ball. -/
theorem process (L : V →L[ℝ] G →L[ℝ] V) {g : Z × V → V} {h : V → ℝ} {u : V → V}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u)
    {B : ℝ} (hB : 0 ≤ B) {K : Set Z} (hK : IsCompact K) (a : P → Z) (ρ : P → P → ℝ → Z)
    (cρ : Continuous (fun z : (P × P) × ℝ => ρ z.1.1 z.1.2 z.2))
    (inside : ∀ i j t, ρ i j t ∈ K)
    (left : ∀ i j t, t ≤ 0 → ρ i j t = a i) (right : ∀ i j t, 1 ≤ t → ρ i j t = a j)
    (diag : ∀ i t, ρ i i t = a i) :
    Nonempty (DrivenFamily (fun i x => truncated (field p L g h u) B hB (a i,x))
      (fun i j t x => truncated (field p L g h u) B hB (ρ i j t,x)) 1) :=
  truncated_family (smooth_field p L hg hh hu) hB hK a ρ 1 cρ inside left right diag

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inside_components (L : V →L[ℝ] G →L[ℝ] V) (g : Z × V → V) (h : V → ℝ) (u : V → V)
    (q : Z) (x : Lifted V) {B : ℝ} (hB : 0 ≤ B) (hx : ‖x‖ ≤ B) :
    let d := truncated (field p L g h u) B hB (q,x)
    d.fst = velocity A (p.k (h x.snd)) x.fst ∧
    d.snd = -tangent (L x.snd) (g (q,x.snd)+((x.fst+2)*deriv p.k (h x.snd)) • u x.snd) := by
  dsimp only [truncated]
  rw [cutoff_one hB hx,one_smul]
  exact downward_components p (L x.snd) h x _ _

/-- At a critical point both the physical and the scalar equations are
stationary, including when the global cutoff is active. Strict descent
holds on every segment contained in the ball of agreement. -/
theorem autonomous_tests (L : V →L[ℝ] G →L[ℝ] V) {g : Z × V → V} {h : V → ℝ} {u : V → V}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hu : ContDiff ℝ ∞ u)
    (f : Z → V → ℝ) (df : ∀ q v, HasGradientAt (f q) (g (q,v)) v)
    (dh : ∀ v, HasGradientAt h (u v) v) {B : ℝ} (hB : 0 ≤ B)
    (a : P → Z) (ρ : P → P → ℝ → Z)
    (U : DrivenFamily (fun i x => truncated (field p L g h u) B hB (a i,x))
      (fun i j t x => truncated (field p L g h u) B hB (ρ i j t,x)) 1) (i : P) (x : Lifted V) :
    let F := liftedAction p (f (a i)) h
    (fderiv ℝ F x = 0 → ∀ t, U.flow i t x = x) ∧
    ∀ t, 0 < t → (∀ s ∈ Icc 0 t, ‖U.flow i s x‖ ≤ B) →
      F (U.flow i t x) ≤ F x ∧
      (F (U.flow i t x) = F x → fderiv ℝ F x = 0) := by
  let G₀ (y : Lifted V) := liftedGradient p h y (g (a i,y.snd)) (u y.snd)
  have grad (y : Lifted V) : HasGradientAt (liftedAction p (f (a i)) h) (G₀ y) y :=
    lifted_gradient p y (df _ _) (dh _)
  obtain ⟨K,_,bounds⟩ := truncated_bounds (smooth_field p L hg hh hu) hB (isCompact_singleton (x := a i))
  have lip := (bounds _ rfl).1
  constructor
  · intro crit t
    apply U.resting i K lip _ t
    change cutoff B hB x • -tangent (liftedPhase L x) (G₀ x) = 0
    rw [(gradient_zero_iff (grad x)).mp crit]
    simp [tangent,scalar]
  · intro t ht inside
    apply strict_descent U i _ G₀ (liftedPhase L) grad K lip {y | ‖y‖ ≤ B} _ ht inside
    intro y hy
    change cutoff B hB y • -tangent (liftedPhase L y) (G₀ y) = _
    rw [cutoff_one hB hy,one_smul]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
