-- Adapted from: here:o070
import Submission.Lib.CoulombTrialData
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Physical coordinates and equations of a scalar-stabilized ordinary Coulomb window. -/

noncomputable section

namespace Submission.Lib.CoulombGalerkin

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation Submission.Lib.CoulombTrialData
open MeasureTheory Set
open scoped Manifold ContDiff Gradient Interval Classical BigOperators

private def bump : ContDiffBump (1/2 : ℝ) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Common monotone unit step for interpolating the two endpoint actions. -/
def step (t : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..t, bump x) / (∫ x in (0:ℝ)..1, bump x)

def ramp (p q t : ℝ) : ℝ := (1-step t)*p + step t*q

/-- The broad wall is flat on both sides. Its width can vary independently of its height. -/
structure Wall (A U κ : ℝ) where
  outer : ℝ
  outer_gt : U < outer
  profile : ℝ → ℝ
  smooth : ContDiff ℝ ∞ profile
  inner_value : ∀ t ≤ U, profile t = 0
  outer_value : ∀ t ≥ outer, profile t = 2*A
  range : ∀ t, profile t ∈ Icc 0 (2*A)
  slope : ∀ t, deriv profile t ∈ Icc 0 κ
  curvature : ∀ t, |deriv (deriv profile) t| ≤ κ

def Wall.potential {A U κ : ℝ} (K : Wall A U κ) (s H : ℝ) : ℝ :=
  A*(s-1)^2*(s+2)/3 + (s+2)*K.profile H

def width (F : Finset ℚ) : ℝ := 1 + ∑ q : ↥F, |(q.val : ℝ)-1|

def sampleCoordinate (F : Finset ℚ) (q : ↥F) : ℝ :=
  (1+((q.val : ℝ)-1)/width F)/2

def twist (p : unitInterval) : ℝ := min (2*(p:ℝ)) 1

def coupling (F : Finset ℚ) (p : unitInterval) : ℝ :=
  1 + width F * max 0 (2*(p:ℝ)-1)

abbrev Modes (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

def origin (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : Configuration I M := by
  let (x : M) : ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
    inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  exact ⟨0,0,0⟩

/-- The based primitive of an exact mode has zero mean and belongs to the scalar
part of the absolute reference window. Its metric is the L² metric of its differential. -/
def scalarModes (k : ℕ) : Set (M → ℝ) :=
  {f | (fun x => ((0 : Fin 3 → ℝ), (0 : Spinor), f x)) ∈
    Submodule.span ℝ {v | ∃ ev : ℝ, |ev| ≤ k ∧ Eigen g 0 (origin I M) 0 ev v} ∧
    (∫ x, f x ∂g.vol) = 0}

/-- Real orthonormal presentations of the spatial and exact windows. The pairing
with every test vector specifies the compressed based phase map, including its sign. -/
structure Window (k : ℕ) where
  spatialRank : ℕ
  exactRank : ℕ
  field : Modes spatialRank →ₗ[ℝ] (M → Variation)
  field_range : Set.range field = columns g 0 (origin I M) k
  field_metric : ∀ v w, inner ℝ v w =
    ∫ x, inner ℝ (fiberEquiv (field v x)) (fiberEquiv (field w x)) ∂g.vol
  primitive : Modes exactRank →ₗ[ℝ] (M → ℝ)
  primitive_range : Set.range primitive = scalarModes g k
  exact_metric : ∀ v w, inner ℝ v w =
    ∫ x, ∑ j, g.frame.deriv j (primitive v) x * g.frame.deriv j (primitive w) x ∂g.vol
  harmonic : Submodule ℝ (Modes spatialRank)
  harmonic_spec : ∀ d, d ∈ harmonic ↔
    hessian g 0 (origin I M) 0 (field d) = 0 ∧ ∀ x, (field d x).2.1 = 0
  phaseMap : Modes spatialRank →L[ℝ] Modes exactRank →L[ℝ] Modes spatialRank
  phase_pair : ∀ d u v, inner ℝ (phaseMap d u) v =
    ∫ x, realPair ((primitive u x) • (Complex.I • (field d x).2.1)) (field v x).2.1 ∂g.vol

variable {g} {k : ℕ}

def Window.graphNorm (W : Window g k) (v : Modes W.spatialRank) : ℝ :=
  Real.sqrt (‖v‖^2 + ∫ x, ‖fiberEquiv (hessian g 0 (origin I M) 0 (W.field v) x)‖^2 ∂g.vol)

def Window.height (W : Window g k) (v : Modes W.spatialRank) : ℝ :=
  Real.sqrt (1+‖W.harmonic.orthogonalProjectionOnto v‖^2)

variable (g)

/-- Physical action at connection h+b, with the constant at b=Φ=0 removed. -/
def translatedAction (h : OneForm I (M := M)) (r : ℝ) (v : M → Variation) : ℝ :=
  let b := fun x => (v x).1
  let Φ := fun x => (v x).2.1
  (∫ x, ∑ j, g.frame.curl b x j * b x j ∂g.vol)/2 +
    r*(∫ x, ∑ j, g.frame.components a x j * b x j ∂g.vol) +
    (∫ x, realPair (g.frame.dirac (fun y j => g.frame.components h y j + b y j) Φ x) (Φ x) ∂g.vol)/2

def sampleOffset (h : OneForm I (M := M)) (r : ℝ) : ℝ :=
  let b := g.frame.components h
  (-(∫ x, ∑ j, b x j * g.frame.curl b x j ∂g.vol) +
    r*(∫ x, ∑ j, g.frame.components a x j * g.frame.curl b x j ∂g.vol))/2

def baseAction (h : OneForm I (M := M)) (F : Finset ℚ) (p : unitInterval) (v : M → Variation) : ℝ :=
  let α := twist p
  let r := coupling F p
  (1-α)*translatedAction g 0 r v + α*translatedAction g h r v + α*sampleOffset g h r

/-- One physical realization, including the correction and the actual two-time maps.
The extra real coordinate is scalar stabilization. The gauge scalar lives in the exact
window and enters the velocity via the adjoint of the phase map. -/
structure Model (h : OneForm I (M := M)) (F : Finset ℚ) (L η : ℝ)
    {A U κ : ℝ} (K : Wall A U κ) (D B : ℝ) (n : ℕ) where
  window : Window g n
  family : Family ↥F
  coord : family.Space ≃L[ℝ] ℝ × Modes window.spatialRank
  coord_rotate : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, (coord (rotate z x)).1 = (coord x).1 ∧
    ∀ y, window.field (coord (rotate z x)).2 y =
      ((window.field (coord x).2 y).1, z • (window.field (coord x).2 y).2.1, 0)
  reference : family.referenceIndex =
    negativeDimension (columns g 0 (origin I M) n) (shiftedForm g 0 (origin I M) 0 0)
  sample : ∀ q, (family.sample q : ℝ) = sampleCoordinate F q
  morse : Modes window.spatialRank → ℝ
  morse_smooth : ContDiff ℝ ∞ morse
  morse_invariant : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, morse (coord (rotate z x)).2 = morse (coord x).2
  base : ∀ p x, family.base p x =
    baseAction g h F p (window.field (coord x).2) + morse (coord x).2 +
      K.potential (coord x).1 (window.height (coord x).2)
  height : ∀ x, family.height x = η * window.height (coord x).2
  block : ∀ x, x ∈ family.block ↔ window.graphNorm (coord x).2 ≤ B ∧
    window.height (coord x).2 ≤ K.outer+D ∧ (coord x).1 ∈ Icc (-2:ℝ) 2
  cap : family.Space → ℝ
  cap_smooth : ContDiff ℝ ∞ cap
  cap_block : ∀ x ∈ family.block, cap x = 1
  cap_invariant : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, cap (rotate z x) = cap x
  ode : ∀ (i j : Parameter) (s : ℝ) (x : family.Space) (t : ℝ),
    let path := fun u => (family.ramps.ramp i j).evolve () s u x
    let y := coord (path t)
    let J := window.phaseMap y.2
    let w := gradient (fun v => ramp (family.action L i (coord.symm (y.1,v)))
      (family.action L j (coord.symm (y.1,v))) t) y.2
    HasDerivAt (fun u => (coord (path u)).1)
      (-(cap (path t))*(A*(y.1^2-1) + K.profile (window.height y.2))) t ∧
    HasDerivAt (fun u => (coord (path u)).2) (-(cap (path t)) • (w + J (J.adjoint w))) t

/-- All three norms are in the physical spatial metric and measured before gauge change. -/
def Model.Small {h : OneForm I (M := M)} {F : Finset ℚ} {L η A U κ D B : ℝ}
    {K : Wall A U κ} {n : ℕ} (P : Model g h F L η K D B n) (ε : ℝ) : Prop :=
  ∀ v, P.window.graphNorm v ≤ B → |P.morse v| ≤ ε ∧
    ‖gradient P.morse v‖ ≤ ε ∧ ‖fderiv ℝ (gradient P.morse) v‖ ≤ ε

/-- Stationary observations at the marked fibers of one ordinary window. -/
structure Marked (h : OneForm I (M := M)) {F : Finset ℚ} (P : Family ↥F)
    (L V H₀ C S R δ : ℝ) (k : ℕ) : Prop where
  full_measure : ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈ P.good
  regular : ∀ t ∈ P.good, ∀ p : unitInterval, p = 0 ∨ p ∈ Set.range P.sample →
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
      |P.base (P.sample q) x - Submission.Lib.MonopoleCurve.criticalValue g h (q.val : ℝ) u| ≤ δ

end Submission.Lib.CoulombGalerkin
