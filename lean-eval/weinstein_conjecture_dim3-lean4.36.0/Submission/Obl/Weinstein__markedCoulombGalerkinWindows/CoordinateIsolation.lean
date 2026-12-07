-- Adapted from this LOT tree, o070/x0171 at deb4397, CoordinateIsolation.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CoordinateIsolation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FiniteFamilyCoordinates

/-! Isolation tests on the physical coordinates of a finite Morse family. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FlowCoordinates

open Set Submission.Lib.IsolatedRampIndex.FiniteIsolation Submission.Lib.FiniteMorseApproximation
open scoped ContDiff

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b c : ℕ}
  (e : V ≃L[ℝ] State b c) (index₀ : ℕ) (sample : Q → unitInterval)
  (base : unitInterval → V → ℝ) (height : V → ℝ) (N : Set V)
  (φ : Parameter → Flow ℝ V) (R : RampFamily φ 1) (good : Set unitInterval)

local notation "F" => family e index₀ sample base height N φ R good

/-- The cost of a leg measured in the original coordinates. -/
def work (A : Parameter → V → ℝ) (T : ℝ) (p q : Parameter) (C : ℝ) : Prop :=
  ∀ t u : ℝ, t ≤ -T → 1+T ≤ u → ∀ x : V,
    (∀ v ∈ Icc t u, (R.ramp p q).evolve () t v x ∈ N) →
    A q ((R.ramp p q).evolve () t u x) ≤ A p x + C

/-- Rotation, gradient descent, isolation, and work estimates can all be checked
before changing coordinates to the finite circle representation. -/
theorem isolated (L C : ℝ) (Tz : ∀ z : ℂ, ‖z‖ = 1 → V → V)
    (eqv : ∀ z hz x, e (Tz z hz x) = rotate z (e x))
    (compact : IsCompact N) (invariant : ∀ z hz x, x ∈ N → Tz z hz x ∈ N)
    (bc : Continuous (Function.uncurry base)) (bs : ∀ p, ContDiff ℝ ∞ (base p))
    (bi : ∀ p z hz x, base p (Tz z hz x) = base p x)
    (hn : ∀ x, 0 ≤ height x) (hs : ContDiff ℝ ∞ height)
    (hi : ∀ z hz x, height (Tz z hz x) = height x)
    (ri : ∀ p q s t z hz x, (R.ramp p q).evolve () s t (Tz z hz x) =
      Tz z hz ((R.ramp p q).evolve () s t x))
    (aut : ∀ p x, (fderiv ℝ (action base height L p) x = 0 → ∀ t, φ p t x = x) ∧
      ∀ t, 0 < t → (∀ s ∈ Icc 0 t, φ p s x ∈ N) →
        action base height L p (φ p t x) ≤ action base height L p x ∧
        (action base height L p (φ p t x) = action base height L p x →
          fderiv ℝ (action base height L p) x = 0))
    {T κ : ℝ} (hT : 0 ≤ T) (win : R.Window N T) (hκ : 0 < κ)
    (cost : ∀ p q : Parameter, |(p.1:ℝ)-(q.1:ℝ)| < κ →
      work N φ R (action base height L) T p q C ∧
      (p.2 = q.2 → q.1 ≤ p.1 → work N φ R (action base height L) T p q 0)) :
    (F).Isolated L C := by
  have diff (p : Parameter) (x : V) : DifferentiableAt ℝ (action base height L p) x :=
    ((bs p.2).differentiable (by simp) x).add ((hs.differentiable (by simp) x).const_mul _)
  have crit (p : Parameter) (x : V) := coordinate_critical e index₀ sample base height N φ R good
    L p x (diff p x)
  have flow_at (p : Parameter) (t : ℝ) (x : V) : (F).flow p t (e x) = e (φ p t x) :=
    congrArg (fun w => e (φ p t w)) (e.symm_apply_apply x)
  refine ⟨compact.image e.continuous,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro z hz _ ⟨x,hx,rfl⟩
    exact ⟨Tz z hz x,invariant z hz x hx,eqv z hz x⟩
  · exact bc.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  · exact fun p => (bs p).comp e.symm.contDiff
  · intro p z hz y
    obtain ⟨x,rfl⟩ := e.surjective y
    change base p (e.symm (rotate z (e x))) = base p (e.symm (e x))
    rw [← eqv z hz,e.symm_apply_apply,e.symm_apply_apply,bi]
  · exact fun y => hn (e.symm y)
  · exact hs.comp e.symm.contDiff
  · intro z hz y
    obtain ⟨x,rfl⟩ := e.surjective y
    change height (e.symm (rotate z (e x))) = height (e.symm (e x))
    rw [← eqv z hz,e.symm_apply_apply,e.symm_apply_apply,hi]
  · intro p q s t z hz y
    obtain ⟨x,rfl⟩ := e.surjective y
    change e ((R.ramp p q).evolve () s t (e.symm (rotate z (e x)))) =
      rotate z (e ((R.ramp p q).evolve () s t (e.symm (e x))))
    rw [← eqv z hz x,e.symm_apply_apply,e.symm_apply_apply,ri,eqv]
  · rintro p _ ⟨x,_,rfl⟩ hx t
    rw [flow_at,(aut p x).1 ((crit p x).mp hx)]
  · intro p y t ht inside
    obtain ⟨x,rfl⟩ := e.surjective y
    have bound (s : ℝ) (h : s ∈ Icc 0 t) : φ p s x ∈ N := by
      have inc := inside s h
      rw [flow_at] at inc
      exact e.injective.mem_set_image.mp inc
    obtain ⟨le,strict⟩ := (aut p x).2 t ht bound
    rw [flow_at,coordinate_action,coordinate_action,crit]
    exact ⟨le,strict⟩
  · refine ⟨T,hT,window e.toHomeomorph win,κ,hκ,fun p q near => ?_⟩
    obtain ⟨h₁,h₂⟩ := cost p q near
    exact ⟨leg e index₀ sample base height N φ R good h₁,
      fun same down => leg e index₀ sample base height N φ R good (h₂ same down)⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FlowCoordinates
