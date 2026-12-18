import Submission.Lib.CliffordGauge

/-! # Height-preserving coordinates on interior graphs

Near the section zero set, `γ (y,h)` is a representative of the ray
with base coordinate `y` and value `h` of the reference profile.
The chart projects onto `y` by `π`, and `R` restores the dilation.
Only local identities on the part of positive height are required.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordInterior
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge

/-- A chart of the reference zero set, with the same interval of normal
coordinates at every base point. The last condition gives the ambient
germ of a ball element in terms of its trace on the chart. -/
structure Chart (H : Profile) (δ b : ℝ) where
  U : Set Y
  q : Y → Point
  γ : Y × ℝ → Point
  π : Point → Y
  R : Profile
  isOpen : IsOpen U
  smooth_q : ∀ y ∈ U, ContDiffAt ℝ ∞ q y
  section_mem : ∀ y ∈ U, q y ∈ unitSection
  pos : ∀ y ∈ U, 0 < (q y).2
  zero : ∀ y ∈ U, γ (y,0) = q y
  smooth_γ : ∀ y ∈ U, ∀ h : ℝ, |h| < b → ContDiffAt ℝ ∞ γ (y,h)
  smooth_π : ∀ y ∈ U, ∀ h : ℝ, |h| < b → ContDiffAt ℝ ∞ π (γ (y,h))
  smooth_R : ∀ y ∈ U, ∀ h : ℝ, |h| < b → ContDiffAt ℝ ∞ R (γ (y,h))
  value : ∀ y ∈ U, ∀ h : ℝ, |h| < b → H (γ (y,h)) = h
  height : ∀ y ∈ U, ∀ h : ℝ, |h| < b → (γ (y,h)).2 = (q y).2
  proj : ∀ y ∈ U, ∀ h : ℝ, |h| < b → π (γ (y,h)) = y
  scale : ∀ y ∈ U, ∀ h : ℝ, |h| < b → R (γ (y,h)) = 1
  onto : ∀ y ∈ U, ∀ h : ℝ, |h| < b →
    Function.Surjective (fun v : X => fderiv ℝ π (γ (y,h)) (v,0))
  germ : ∀ V : Profile, InBall H δ V → ∀ y ∈ U, ∀ h : ℝ, |h| < b →
    ∀ᶠ p in 𝓝 (γ (y,h)), V p = R p * V (q (π p))

/-- Common normal width for a cover of the positive-height part of the
reference zero set. No uniform radius in the base variables is assumed. -/
def Covers (H : Profile) (δ b : ℝ) : Prop :=
  ∀ p ∈ unitSection, 0 < p.2 → H p = 0 →
    ∃ C : Chart H δ b, ∃ y ∈ C.U, C.q y = p

end Submission.Lib.CliffordInterior
