-- Adapted from: here:o063
import Submission.Lib.FiniteMorseApproximation
import Submission.Lib.FramedHessianL2

/-! Ordinary Coulomb cutoff forms and physical observations for a trial block. -/

noncomputable section

namespace Submission.Lib.CoulombTrialData

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.FiniteMorseApproximation
open MeasureTheory Set
open scoped Manifold ContDiff Classical

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

/-- The spatial Coulomb part of the absolute reference spectral window. -/
def columns (r : ℝ) (u : Configuration I M) (k : ℕ) : Set (M → Variation) :=
  {v | v ∈ Submodule.span ℝ {w | ∃ ev : ℝ, |ev| ≤ k ∧ Eigen g r u 0 ev w} ∧
    (∀ x, (v x).2.2 = 0) ∧ ∀ x, g.frame.divergence (fun y => (v y).1) x = 0}

/-- Negative inertia by restriction to strictly negative real subspaces. -/
def negativeDimension {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Set X) (form : X → ℝ) : ℕ :=
  sSup {n | ∃ W : Submodule ℝ X, (W : Set X) ⊆ S ∧ Module.finrank ℝ W = n ∧
    ∀ v ∈ W, v ≠ 0 → form v < 0}

/-- Quadratic form of the extended Hessian shifted by a scalar multiple of the physical metric. -/
def shiftedForm (r : ℝ) (u : Configuration I M) (t σ : ℝ) (v : M → Variation) : ℝ :=
  ∫ x, inner ℝ (fiberEquiv (hessian g r u t v x)) (fiberEquiv (v x)) +
    σ * ‖fiberEquiv (v x)‖ ^ 2 ∂g.vol

/-- On a fixed spinor the phase condition in this definition holds on the entire window. -/
def degreeBand (r : ℝ) (u : Configuration I M) (k : ℕ) (δ : ℝ) (z : ℤ) : Prop :=
  let W := columns g r u k
  let T := {v ∈ W | (∫ x, realPair (Complex.I • u.spinor x) (v x).2.1 ∂g.vol) = 0}
  let ref := (negativeDimension W (shiftedForm g r u 0 0) : ℤ) -
    (if u.spinor = 0 then 0 else 1)
  ref - negativeDimension T (shiftedForm g r u 1 (-δ)) ≤ z ∧
    z ≤ ref - negativeDimension T (shiftedForm g r u 1 δ)

/-- The raw radius is measured before any large gauge transformation. -/
def sobolevSize (u : Configuration I M) : ℝ :=
  let b := g.frame.components u.potential
  ∫ x, ‖b x‖^2 + ‖u.spinor x‖^2 +
    ∑ j, (‖g.frame.deriv j b x‖^2 + ‖g.frame.deriv j u.spinor x‖^2) ∂g.vol

structure StationaryTrial (h : OneForm I (M := M)) (r S R δ : ℝ) (k : ℕ)
    (u : Configuration I M) (z : ℤ) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, Spinor) ∞ u.spinor
  curvature : IsExteriorDerivative I u.potential u.curvature
  spin : (∫ x, ‖u.spinor x‖ ^ 4 ∂g.vol) ≤ S
  size : sobolevSize g u ≤ R
  defect : (∫ x, ‖g.frame.dirac (g.frame.components u.potential) u.spinor x‖^2 +
    ∑ j, (g.frame.magnetic u.curvature x j - r * (moment j (u.spinor x) -
      g.frame.components a x j) - g.frame.curl (g.frame.components h) x j)^2 ∂g.vol) ≤ δ
  band : degreeBand g r u k δ z

/-- Physical information at a stationary limit of low-defect trials. -/
def StationaryComparison (h : OneForm I (M := M)) (r τ : ℝ)
    (u : Configuration I M) (z : ℤ) : Prop :=
  ∃ (w : Configuration I M) (j : ℤ), Solves g h r w ∧ HasGrading g r w j ∧
    (u.spinor = 0 → w.spinor = 0) ∧ |z-j| ≤ (windowRank g r w 1 1 : ℤ) + 2 ∧
    (w.spinor ≠ 0 → inGap g r w 1 0 → z = j) ∧
    |MonopoleCurve.criticalValue g h r u - MonopoleCurve.criticalValue g h r w| ≤ τ

/-- An entire temporal cylinder with bounded magnetic forcing and an action loss inequality. -/
def ForcedCrossing (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (δ l v : ℝ) : Prop :=
  ∃ (B : ℝ × M → Fin 3 → ℝ) (Φ : ℝ × M → Spinor) (A : ℝ → ℝ),
    let β := fun (t : ℝ) (x : M) (j : Fin 3) => deriv (fun s => B (s,x) j) t
    let ψ := fun (t : ℝ) (x : M) => deriv (fun s => Φ (s,x)) t
    let curlB := fun t => g.frame.curl (fun x => B (t,x))
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ B ∧
    ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,Spinor) ∞ Φ ∧
    (∀ t x j, |β t x j + curlB t x j - moment j (Φ (t,x))/2 +
      ρ t * g.frame.components a x j - g.frame.curl (g.frame.components h) x j| ≤ δ) ∧
    (∀ t x, ψ t x + g.frame.dirac (fun y => B (t,y)) (fun y => Φ (t,y)) x = 0) ∧
    (∀ t ≤ 0, A t ≤ l) ∧ (∀ t ≥ 1, v ≤ A t) ∧
    ∀ t, ∃ dA, HasDerivAt A dA t ∧ dA ≤ ∫ x, -(∑ j, (β t x j)^2) -
      realPair (ψ t x) (ψ t x) + deriv ρ t / 2 * ∑ j, g.frame.components a x j *
        curlB t x j ∂g.vol

def relativeDegree {Q : Type*} (P : Family Q) (L : ℝ) (p : Parameter) (x : P.Space) : ℤ :=
  (P.referenceIndex : ℤ) - (if x.2 = 0 then 0 else 1) - index (P.action L p) x

/-- Observations on one cutoff. The sample test also covers the bounded endpoint-action range. -/
structure BlockObservations (h : OneForm I (M := M)) {F : Finset ℚ}
    (ρ : ↥F → ↥F → ℝ → ℝ) (P : Family ↥F) (L V H₀ C S R δ : ℝ) (k : ℕ) : Prop where
  full_measure : ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈ P.good
  regular : ∀ t ∈ P.good, ∀ p : unitInterval, p = 0 ∨ p ∈ range P.sample →
    ∀ x, P.LowCritical L V (t,p) x → regularOrbit (P.action L (t,p)) x
  reference : ∀ t ∈ P.good, ∃ x : P.Space, P.LowCritical L V (t,0) x ∧
    x.2 = 0 ∧ |P.action L (t,0) x| ≤ H₀ ∧
    (∀ y, P.LowCritical L V (t,0) y → y.2 = 0 → y = x) ∧
    ((P.referenceIndex : ℤ) - index (P.action L (t,0)) x) % 2 = 0
  unit_trial : ∀ t ∈ P.good, ∀ x, P.LowCritical L V (t,0) x →
    ∃ u : Configuration I M, (x.2 = 0 ↔ u.spinor = 0) ∧
      StationaryTrial g 0 1 S R δ k u (relativeDegree P L (t,0) x)
  sample_trial : ∀ t ∈ P.good, ∀ q x, P.LowCritical L (max V (H₀+C+1)) (t,P.sample q) x →
    ∃ u : Configuration I M, (x.2 = 0 ↔ u.spinor = 0) ∧
      StationaryTrial g h (q.val : ℝ) S R δ k u (relativeDegree P L (t,P.sample q) x) ∧
      |P.base (P.sample q) x - MonopoleCurve.criticalValue g h (q.val : ℝ) u| ≤ δ
  crossing : ∀ t ∈ P.good, ∀ p q l v y, |l| ≤ H₀+C+2 → |v| ≤ H₀+C+2 →
    P.Crosses L t p q l v y → ForcedCrossing g h (ρ p q) δ (l+δ) (v-δ)

end Submission.Lib.CoulombTrialData
