-- Adapted from this LOT tree, o070/x0171 at deb4397, WallSymmetry.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallEvolution

/-! Transport of the corrected metric gradient and the auxiliary scalar
through a physical linear isometry. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
open CoulombMetric
open scoped ContDiff Gradient RealInnerProductSpace

variable {V G Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem invariant_gradient (U : V ≃ₗᵢ[ℝ] V) {m : V → ℝ} (hm : Differentiable ℝ m)
    (inv : ∀ v, m (U v) = m v) (v : V) : ∇ m (U v) = U (∇ m v) := by
  let T := U.toContinuousLinearEquiv.toContinuousLinearMap
  have eqn : m ∘ U = m := funext inv
  have ds := ((hm (U v)).hasGradientAt.hasFDerivAt.comp v T.hasFDerivAt)
  rw [eqn] at ds
  have agree := ds.unique (hm v).hasGradientAt.hasFDerivAt
  apply ext_inner_right ℝ
  intro w
  obtain ⟨x,rfl⟩ := U.surjective w
  rw [U.inner_map_map]
  exact DFunLike.congr_fun agree x

def liftCircle (U : V ≃ₗᵢ[ℝ] V) : Lifted V ≃ₗᵢ[ℝ] Lifted V :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ ℝ) U

omit [CompleteSpace V] in
theorem liftCircle_fst (U : V ≃ₗᵢ[ℝ] V) (x : Lifted V) : (liftCircle U x).fst = x.fst := rfl

omit [CompleteSpace V] in
theorem liftCircle_snd (U : V ≃ₗᵢ[ℝ] V) (x : Lifted V) : (liftCircle U x).snd = U x.snd := rfl

theorem lifted_field_equivariant [FiniteDimensional ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A R κ : ℝ} (p : Transition A R κ) (U : V ≃ₗᵢ[ℝ] V)
    (L : V →L[ℝ] G →L[ℝ] V) (r : Z × V → V) (h : V → ℝ) (u : V → V)
    (hl : ∀ v z, L (U v) z = U (L v z)) (hr : ∀ q v, r (q,U v) = U (r (q,v)))
    (hh : ∀ v, h (U v) = h v) (hu : ∀ v, u (U v) = U (u v))
    {B : ℝ} (hB : 0 ≤ B) (q : Z) (x : Lifted V) :
    RegularizedFlow.truncated (field p L r h u) B hB (q,liftCircle U x) =
      liftCircle U (RegularizedFlow.truncated (field p L r h u) B hB (q,x)) := by
  refine downward_equivariant (liftedPhase L) (liftCircle U) ?_ ?_ hB q x
  · intro y z
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).injective
    exact Prod.ext rfl (hl y.snd z)
  · intro a y
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).injective
    apply Prod.ext
    · change -velocity A (p.k (h (U y.snd))) y.fst = -velocity A (p.k (h y.snd)) y.fst
      rw [hh]
    · change r (a,U y.snd) + ((y.fst+2)*deriv p.k (h (U y.snd))) • u (U y.snd) =
        U (r (a,y.snd) + ((y.fst+2)*deriv p.k (h y.snd)) • u y.snd)
      rw [hr,hh,hu,map_add,map_smul]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
