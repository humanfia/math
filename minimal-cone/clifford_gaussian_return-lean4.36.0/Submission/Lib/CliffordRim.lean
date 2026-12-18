import Submission.Lib.CliffordGauge
import Submission.Lib.CliffordSamples.Taylor

/-! # Ambient equations in physical height near a rim zero

A point can be moved along its tube fiber to a prescribed value of the
base profile. At a fixed base point this gives a scalar equation on the
ambient variables. The height row of the principal matrix has a factor
`4 * l * s`. We keep this factor explicit when specifying the equation.
-/

open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordRim
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge

abbrev Move := Point × ℝ → Point
abbrev Index := Option (Fin 5)
abbrev Jet := ℝ × (Point →L[ℝ] ℝ)
abbrev Args := Point × ℝ × ℝ × Jet

/-- Move p on its fiber until H has value h, keeping s fixed.
Ball elements are constant on a small central part of each fiber. -/
structure Fiber (H : Profile) (δ : ℝ) (o : Point) (b : Move) : Prop where
  smooth : ∀ᶠ z in 𝓝 (o,(0:ℝ)), ContDiffAt ℝ ∞ b z
  height : ∀ᶠ z in 𝓝 (o,(0:ℝ)), (b z).2 = z.1.2
  level : ∀ᶠ z in 𝓝 (o,(0:ℝ)), H (b z) = z.2
  self : ∀ᶠ p in 𝓝 o, b (p,H p) = p
  back : ∀ᶠ z in 𝓝 (o,(0:ℝ)), b (b z,H z.1) = z.1
  trace : ∀ᶠ z in 𝓝 (o,(0:ℝ)), 0 ≤ z.1.2 → ∀ V : Profile, InBall H δ V → V (b z) = V z.1

/-- Residual pulled back from the moving zero. The second derivative
along the fiber vanishes for the displacements under consideration. -/
def pulled (H : Profile) (b : Move) (l t : ℝ) (w : Profile) (p : Point) :=
  residual H l t (H + (fun y => w (b (y,H p)))) (b (p,-w p)) +
    deriv (deriv (fun h => w (b (p,h)))) (H p)

/-- Coefficients evaluated at (point, parameter, path time, first jet).
The last two fields of the principal part have the height factor removed. -/
structure Law where
  spatial : Fin 5 → Fin 5 → Args → ℝ
  mixed : Fin 5 → Args → ℝ
  normal : Args → ℝ
  lower : Args → ℝ

def factor (z : Args) : ℝ := 4 * z.2.1 * z.1.2

def Law.entry (L : Law) (z : Args) : Index → Index → ℝ
  | some i, some j => L.spatial i j z
  | none, some i => factor z * L.mixed i z
  | some i, none => factor z * L.mixed i z
  | none, none => factor z * L.normal z

def Law.eval (L : Law) (l t : ℝ) (w : Profile) (p : Point) : ℝ :=
  let z : Args := (p,l,t,w p,fderiv ℝ w p)
  (∑ i, ∑ j, L.entry z i j * CliffordSamples.partials w [i,j] p) + L.lower z

/-- The open conditions are required just at the base first jet.
The inhomogeneous term vanishes at zero parameter on the half-space. -/
structure Regular (L : Law) (o : Point) : Prop where
  coeff : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ z in 𝓝 ((o,0,t,0) : Args),
    (∀ i j, ContDiffAt ℝ ∞ (L.spatial i j) z ∧ L.spatial i j z = L.spatial j i z) ∧
    (∀ i, ContDiffAt ℝ ∞ (L.mixed i) z) ∧
    ContDiffAt ℝ ∞ L.normal z ∧ ContDiffAt ℝ ∞ L.lower z
  space_pos : ∀ t ∈ Icc (0:ℝ) 1, ∀ v : X, v ≠ 0 →
    0 < ∑ i, ∑ j, L.spatial i j (o,0,t,0) * v i * v j
  normal_pos : ∀ t ∈ Icc (0:ℝ) 1, 0 < L.normal (o,0,t,0)
  drift : ∀ t ∈ Icc (0:ℝ) 1,
    0 < deriv (fun r : ℝ => L.lower (o,0,t,0,r • ContinuousLinearMap.snd ℝ X ℝ)) 0
  zero : ∀ᶠ p in 𝓝 o, 0 ≤ p.2 → ∀ t ∈ Icc (0:ℝ) 1, L.lower (p,0,t,0) = 0

/-- A local identity of differential expressions on arbitrary smooth inputs. -/
def Represents (L : Law) (H : Profile) (b : Move) (o : Point) : Prop :=
  ∀ᶠ z in 𝓝 (o,(0:ℝ)), ∀ l t : ℝ, ∀ w : Profile, w z.1 = z.2 →
    ContDiffAt ℝ ∞ w z.1 → L.eval l t w z.1 = pulled H b l t w z.1

def Law.linear (L : Law) (e t : ℝ) (V W : Profile) (p : Point) : ℝ :=
  deriv (fun r : ℝ => L.eval (e^2+r^2) t (e • V + r • W) p) 0

/-- The local equations on a common neighborhood in (point, scale). -/
def Equations (L : Law) (H : Profile) (δ : ℝ) (o : Point) : Prop :=
  ∀ᶠ z in 𝓝 (o,(0:ℝ)), 0 ≤ z.1.2 → 0 < z.2 → ∀ t ∈ Icc (0:ℝ) 1,
    ∀ V : Profile, InBall H δ V → OnPath H (z.2^2) t (H + z.2 • V) →
    L.eval (z.2^2) t (z.2 • V) z.1 = 0 ∧
      ∀ W : Profile, InBall H δ W → ¬ Detected H (z.2^2) t (H + z.2 • V) W →
        L.linear z.2 t V W z.1 = 0

end Submission.Lib.CliffordRim
