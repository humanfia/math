-- Adapted from this LOT tree, o070/x0171 at deb4397, FixedRegularity.lean.
-- Adapted from this LOT tree, o063/x0159 at 63b79b2, FixedRegularity.lean.
-- Adapted from this LOT tree, o060/x0158 at 6ed1315, FixedRegularity.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedEigenvalue
import Submission.Lib.FiniteMorseApproximation.Family

/-! # Regular marked fixed orbits of the finite Morse family -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedRegularity

open Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open MeasureTheory Function Filter Set
open scoped ContDiff Topology

variable {b c : ℕ}
private abbrev R (b : ℕ) := Fin b → ℝ
private abbrev Z (c : ℕ) := Fin c → ℂ

/-- The negative unit acts by negation in the normal directions. -/
theorem even_of_invariant {f : State b c → ℝ}
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (x : State b c) :
    f (x.1,-x.2) = f x := by
  simpa [rotate] using inv (-1) (by simp) x

/-- At a fixed field, nondegeneracy of the two coordinate Hessians gives
precisely the regular-orbit condition of the frozen finite family. -/
theorem regular_fixed (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (even : ∀ x : State b c, f (x.1,-x.2) = f x) (u : R b)
    (realBlock : Injective (Hess (fun y => f (y,0)) u))
    (normalBlock : Injective (Hess (fun z => f (u,z)) 0)) : regularOrbit f (u,0) := by
  have inj := injective_fixed f hf even u realBlock normalBlock
  intro v
  have fixed_phase : phase ((u,0) : State b c) = 0 := by simp [phase]
  rw [fixed_phase,Submodule.span_zero_singleton]
  simpa only [Submodule.mem_bot] using (show Hess f (u,0) v = 0 ↔ v = 0 from
    ⟨fun h => inj (h.trans (map_zero _).symm), fun h => by rw [h,map_zero]⟩)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hessian_add_mul (f g : V → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (s : ℝ) (x : V) : Hess (fun y => f y + s*g y) x = Hess f x + s • Hess g x := by
  have first (y : V) : fderiv ℝ (fun z => f z + s*g z) y = fderiv ℝ f y + s • fderiv ℝ g y :=
    ((hf.differentiable (by simp) y).hasFDerivAt.add
      ((hg.differentiable (by simp) y).hasFDerivAt.const_mul s)).fderiv
  change fderiv ℝ _ x = _
  rw [funext first]
  exact (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.add
    (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.const_smul s)).fderiv

private theorem hessian_add_const (f : V → ℝ) (a : ℝ) (v : V) :
    Hess (fun x => f x + a) v = Hess f v := by
  change fderiv ℝ _ v = _
  rw [show fderiv ℝ (fun x => f x + a) = fderiv ℝ f from funext fun x => fderiv_add_const a]

/-- Adding a spinor-only even function preserves the fixed critical equation.
Adding a constant value on the real factor also preserves its Hessian. -/
theorem critical_shift (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (even : ∀ x : State b c, f (x.1,-x.2) = f x) (q : Z c → ℝ) (hq : ContDiff ℝ ∞ q)
    (eq : ∀ z, q (-z) = q z) (s : ℝ) (u : R b) :
    critical (fun x => f x + s*q x.2) (u,0) ↔ critical f (u,0) := by
  have smooth : ContDiff ℝ ∞ (fun x : State b c => f x + s*q x.2) :=
    hf.add (contDiff_const.mul (hq.comp contDiff_snd))
  have inv (x : State b c) : f (x.1,-x.2) + s*q (-x.2) = f x + s*q x.2 := by rw [even,eq]
  rw [critical,critical, fixed_derivative _ smooth inv, fixed_derivative _ hf even]
  simp only [fderiv_add_const]

/-- The mass is specified by its Hessian on the spinors. The family can have
countably many marked branches and its unshifted normal block can vary with
the parameter. The parameter measure may include atoms at prescribed points. -/
theorem exists_regular_shift {P J : Type*} [MeasurableSpace P] [Countable J]
    (μ : Measure P) [SFinite μ] (f : J → P → State b c → ℝ) (u : J → P → R b)
    (hf : ∀ j p, ContDiff ℝ ∞ (f j p))
    (even : ∀ j p (x : State b c), f j p (x.1,-x.2) = f j p x)
    (realBlock : ∀ᵐ p ∂μ, ∀ j, Injective (Hess (fun y => f j p (y,0)) (u j p)))
    (hm : ∀ j, @Measurable _ _ _ (borel _) (fun p => Hess (fun z => f j p (u j p,z)) 0))
    (q : Z c → ℝ) (hq : ContDiff ℝ ∞ q) (eq : ∀ z, q (-z) = q z)
    (B : Z c ≃L[ℝ] (Z c →L[ℝ] ℝ)) (hqB : Hess q 0 = B.toContinuousLinearMap)
    {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ Ioo 0 ε, ∀ᵐ p ∂μ, ∀ j,
      regularOrbit (fun x => f j p x + s*q x.2) (u j p,0) := by
  obtain ⟨s,hs,h⟩ := FixedEigenvalue.exists_small_shift μ B
    (fun j p => Hess (fun z => f j p (u j p,z)) 0) hm hε
  refine ⟨s,hs,?_⟩
  filter_upwards [h,realBlock] with p hn hr j
  have smooth : ContDiff ℝ ∞ (fun x : State b c => f j p x + s*q x.2) :=
    (hf j p).add (contDiff_const.mul (hq.comp contDiff_snd))
  apply regular_fixed _ smooth (fun x => by dsimp; rw [even,eq])
  · simpa only [hessian_add_const] using hr j
  · have hsp : ContDiff ℝ ∞ (fun z => f j p (u j p,z)) := (hf j p).comp (contDiff_const.prodMk contDiff_id)
    rw [hessian_add_mul _ _ hsp hq,hqB]
    exact hn j

/-- A height depending only on real coordinates has zero normal Hessian,
for every penalty parameter. -/
theorem normal_height (f : State b c → ℝ) (height : R b → ℝ) (u : R b) (k : ℝ) :
    Hess (fun z => f (u,z) + k * height u) 0 = Hess (fun z => f (u,z)) 0 :=
  hessian_add_const _ _ _

/-- After shifting a finite set of normal blocks off zero, a whole
neighborhood of further perturbations preserves fixed-orbit regularity for
all penalty parameters when the normal blocks are independent of the penalty. -/
theorem eventually_regular_fixed {A J T : Type*} [TopologicalSpace A] [Finite J]
    (a₀ : A) (f : A → J → T → State b c → ℝ) (u : J → R b)
    (N : J → A → Z c →L[ℝ] Z c →L[ℝ] ℝ) (hN : ∀ j, ContinuousAt (N j) a₀)
    (h₀ : ∀ j, Injective (N j a₀))
    (hf : ∀ a j t, ContDiff ℝ ∞ (f a j t))
    (even : ∀ a j t (x : State b c), f a j t (x.1,-x.2) = f a j t x)
    (realBlock : ∀ a j t, Injective (Hess (fun y => f a j t (y,0)) (u j)))
    (normalBlock : ∀ a j t, Hess (fun z => f a j t (u j,z)) 0 = N j a) :
    ∀ᶠ a in 𝓝 a₀, ∀ j t, regularOrbit (f a j t) (u j,0) := by
  have dual : (Z c →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Z c →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have dim : Module.finrank ℝ (Z c) = Module.finrank ℝ (Z c →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans dual.finrank_eq
  have persist (j : J) : ∀ᶠ a in 𝓝 a₀, Injective (N j a) := by
    have invert : (N j a₀).IsInvertible :=
      ⟨((N j a₀).toLinearMap.linearEquivOfInjective (h₀ j) dim).toContinuousLinearEquiv,rfl⟩
    filter_upwards [(hN j).tendsto.eventually invert.eventually_nhds] with a ha
    obtain ⟨e,he⟩ := ha
    rw [← he]
    exact e.injective
  filter_upwards [Filter.eventually_all.mpr persist] with a ha j t
  exact regular_fixed _ (hf a j t) (even a j t) _ (realBlock a j t) ((normalBlock a j t).symm ▸ ha j)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedRegularity
