import Submission.Lib.ContactMonopole

/-! # Contact monopoles in a spin framing

An oriented orthonormal framing of a three-manifold determines a spin structure.
Its spinors have two global complex components, even when the two contact
eigenlines are nontrivial. A real one-form changes its reference connection by
a scalar imaginary potential. The grading below uses the real extended Hessian,
including its infinitesimal gauge block.
-/

noncomputable section

namespace Submission.Lib.FramedMonopole

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal

abbrev Spinor := ℂ × ℂ
abbrev Variation := (Fin 3 → ℝ) × Spinor × ℝ

/-- Clifford matrices in a positive frame, with volume product equal to one. -/
def cliff (j : Fin 3) (s : Spinor) : Spinor :=
  if j = 0 then (Complex.I * s.1, -Complex.I * s.2)
  else if j = 1 then (-s.2, s.1)
  else (Complex.I * s.2, Complex.I * s.1)

def realPair (s t : Spinor) : ℝ :=
  (star s.1 * t.1 + star s.2 * t.2).re

def moment (j : Fin 3) (s : Spinor) : ℝ :=
  realPair ((-Complex.I) • cliff j s) s

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The metric and orientation are those for which this frame is positive orthonormal. -/
structure Frame (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  vec : Fin 3 → SmoothVectorField I (M := M)
  covec : Fin 3 → OneForm I (M := M)
  dual : ∀ i j x, covec i x (vec j x) = if i = j then 1 else 0
  expand : ∀ x (v : TangentSpace I x), ∑ j, covec j x v • vec j x = v

namespace Frame

variable (f : Frame I M)

def deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : Fin 3) (v : M → V) (x : M) : V :=
  mfderiv I 𝓘(ℝ, V) v x (f.vec j x)

def bracket (i j k : Fin 3) (x : M) : ℝ :=
  f.covec k x (VectorField.mlieBracket I (⇑(f.vec i)) (⇑(f.vec j)) x)

/-- The coefficient of V_k in the Levi-Civita derivative of V_j along V_i. -/
def christoffel (i j k : Fin 3) (x : M) : ℝ :=
  (f.bracket i j k x - f.bracket j k i x + f.bracket k i j x) / 2

def components (P : OneForm I (M := M)) (x : M) (j : Fin 3) : ℝ := P x (f.vec j x)

def magnetic (F : TwoForm I (M := M)) (x : M) (j : Fin 3) : ℝ :=
  F x (f.vec (j + 1) x) (f.vec (j + 2) x)

def curl (b : M → Fin 3 → ℝ) (x : M) (j : Fin 3) : ℝ :=
  f.deriv (j + 1) (fun y => b y (j + 2)) x -
    f.deriv (j + 2) (fun y => b y (j + 1)) x -
    ∑ k, f.bracket (j + 1) (j + 2) k x * b x k

def divergence (b : M → Fin 3 → ℝ) (x : M) : ℝ :=
  ∑ j, (f.deriv j (fun y => b y j) x - ∑ k, f.christoffel j j k x * b x k)

/-- The spin Dirac operator with scalar connection potential iB. -/
def dirac (b : M → Fin 3 → ℝ) (s : M → Spinor) (x : M) : Spinor :=
  ∑ j, cliff j (f.deriv j s x + (Complex.I * (b x j : ℂ)) • s x +
    ∑ k, ∑ l, (f.christoffel j k l x / 4) • cliff k (cliff l (s x)))

def iterDeriv : List (Fin 3) → (M → ℝ) → M → ℝ
  | [], v => v
  | j :: js, v => f.deriv j (iterDeriv js v)

/-- Smallness of the perturbing one-form in a fixed finite differentiability norm. -/
def Small (h : OneForm I (M := M)) (ε : ℝ) : Prop :=
  ∀ (j : Fin 3) (js : List (Fin 3)), js.length ≤ 4 →
    ∀ x, |f.iterDeriv js (fun y => f.components h y j) x| ≤ ε

def boxAxis (j : Fin 3) : BoxSpace :=
  if j = 0 then (1, 0) else if j = 1 then (0, 1) else (0, Complex.I)

def boxDensity (e : OpenPartialHomeomorph BoxSpace M) (p : BoxSpace) : ℝ :=
  |Matrix.det (fun i j : Fin 3 => f.covec i (e p)
    (mfderiv 𝓘(ℝ, BoxSpace) I e p (boxAxis j)))|

end Frame

variable [MeasurableSpace M]

/-- A unit contact form with d a = 2 * a, and the metric volume in the covering charts. -/
structure Background (a : OneForm I (M := M)) (c : BoxCover I M) where
  frame : Frame I M
  unit : ∀ x, ∑ j, (frame.components a x j) ^ 2 = 1
  adapted : ∀ x j, frame.curl (frame.components a) x j = 2 * frame.components a x j
  vol : Measure M
  volumeInChart : ∀ i, vol.restrict (c.chart i '' box) =
    ((volume.restrict box).withDensity (fun p => ENNReal.ofReal (frame.boxDensity (c.chart i) p))).map
      (c.chart i)

structure Configuration (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  potential : OneForm I (M := M)
  curvature : TwoForm I (M := M)
  spinor : M → Spinor

variable {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The lengths of the two projections for Clifford multiplication by the contact form. -/
def alpha (u : Configuration I M) (x : M) : ℝ :=
  Real.sqrt ((realPair (u.spinor x) (u.spinor x) +
    ∑ j, g.frame.components a x j * moment j (u.spinor x)) / 2)

def beta (u : Configuration I M) (x : M) : ℝ :=
  Real.sqrt ((realPair (u.spinor x) (u.spinor x) -
    ∑ j, g.frame.components a x j * moment j (u.spinor x)) / 2)

/-- Three-dimensional contact Seiberg–Witten equations with exact curvature perturbation dh. -/
def Solves (h : OneForm I (M := M)) (r : ℝ) (u : Configuration I M) : Prop :=
  ContMDiff I 𝓘(ℝ, Spinor) ∞ u.spinor ∧
  IsExteriorDerivative I u.potential u.curvature ∧
  (∀ x, g.frame.dirac (g.frame.components u.potential) u.spinor x = 0) ∧
  ∀ x j, g.frame.magnetic u.curvature x j =
    r * (moment j (u.spinor x) - g.frame.components a x j) +
    g.frame.curl (g.frame.components h) x j

def Pointwise (C r : ℝ) (u : Configuration I M) : Prop :=
  ∀ x, alpha g u x ≤ 1 + C / r ∧
    (beta g u x) ^ 2 ≤ C / r * max 0 (1 - (alpha g u x) ^ 2) + C / r ^ 2

def pairing (P : OneForm I (M := M)) (F : TwoForm I (M := M)) : ℝ :=
  ∫ x, ∑ j, g.frame.components P x j * g.frame.magnetic F x j ∂g.vol

def energy (b : ℝ) (u : Configuration I M) : ℝ :=
  b - pairing g a u.curvature

def charge (h : OneForm I (M := M)) (u : Configuration I M) : ℝ :=
  pairing g u.potential u.curvature - 2 * pairing g h u.curvature

/-- The extended real Hessian along the straight path of configurations from (0,0).
The spinor variable has been rescaled by sqrt(2r). -/
def hessian (r : ℝ) (u : Configuration I M) (t : ℝ) (v : M → Variation) (x : M) : Variation :=
  let b := fun y => (v y).1
  let s := fun y => (v y).2.1
  let z := fun y => (v y).2.2
  let Φ := (t * Real.sqrt (2 * r)) • u.spinor x
  let mix := fun j => Complex.I • cliff j Φ
  (fun j => g.frame.curl b x j + realPair (mix j) (s x) - g.frame.deriv j z x,
   g.frame.dirac (fun y j => t * g.frame.components u.potential y j) s x +
     (∑ j, b x j • mix j) + (Complex.I * (z x : ℂ)) • Φ,
   g.frame.divergence b x + realPair (Complex.I • Φ) (s x))

def Eigen (r : ℝ) (u : Configuration I M) (t ev : ℝ) (v : M → Variation) : Prop :=
  ContMDiff I 𝓘(ℝ, Variation) ∞ v ∧ ∀ x, hessian g r u t v x = ev • v x

def inGap (r : ℝ) (u : Configuration I M) (t ev : ℝ) : Prop :=
  ∀ v, Eigen g r u t ev v → v = 0

def windowRank (r : ℝ) (u : Configuration I M) (t w : ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {v | ∃ ev ∈ Ico 0 w, Eigen g r u t ev v})

/-- Spectral flow by local finite-rank spectral projections. The positive window
includes zero, fixing the endpoint convention also for the reference operator. -/
def HasGrading (r : ℝ) (u : Configuration I M) (d : ℤ) : Prop :=
  ∃ (N : ℕ) (s : Fin (N + 1) → ℝ) (w : Fin N → ℝ),
    s 0 = 0 ∧ s (Fin.last N) = 1 ∧ Monotone s ∧
    (∀ j, 0 < w j ∧ ∀ t ∈ Icc (s j.castSucc) (s j.succ),
      inGap g r u t (w j) ∧ inGap g r u t (-(w j))) ∧
    d = ∑ j : Fin N, ((windowRank g r u (s j.succ) (w j) : ℤ) -
      (windowRank g r u (s j.castSucc) (w j) : ℤ))

end Submission.Lib.FramedMonopole
