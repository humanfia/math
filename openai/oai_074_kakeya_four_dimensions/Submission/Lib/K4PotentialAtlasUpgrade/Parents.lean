/- Adapted from: here:o289
   Session x1051, checked commits 45170c911 and b7d45ad82.
   Source: Submission/Obl/k4_profile_adapted_potential_completion/.
   Only the geometric atlas upgrade is exported; no completion theorem is assumed. -/
import Submission.Lib.K4PotentialAtlasUpgrade.Base

noncomputable section
namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentNativeAtlas
open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas.Narrowing
section Native

variable {W m Mp Dp Mf Df q : ℕ} {p : Quadratic.OriginalPath W}
    {N L κ₁ δ₀ σ gain α e : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Geometry N Mp Dp B E)
    {a : Quadratic.AtlasData p} {H : Fin W → Set Ev}
    (ha : a.Valid N L ω ν E B m s gain Mf Df q α e H)

def parent (b : Fin a.n) : StripParent W (p.T a.level) where
  world := p.world (a.original b)
  timeIndex := ⟨p.bin (a.original b), by
    have hl := (ha.2.2.2.2.2.2.2.2.1 b).1
    simpa only [hl] using hp.label_bin (a.original b)⟩
  center := a.center b
  velocity := a.velocity b
  frame := a.frame b
  test := p.test (a.original b)
  trajectories := a.assigned b
  incidences := a.counted b

theorem parent_valid (b : Fin a.n) :
    (parent hp ha b).Valid N Mf Df (N ^ α) (p.r a.level) B E := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 b).2.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, trivial⟩

theorem parent_known (b : Fin a.n) (z : Ev) (hz : z ∈ (parent hp ha b).incidences) :
    b ∈ a.lists (parent hp ha b).world (obs (B (parent hp ha b).world) (δ N L) z) := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 b).2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hknown⟩ := hc
  exact hknown z hz

theorem parent_disjoint (b b' : Fin a.n) (hne : b ≠ b')
    (hw : (parent hp ha b).world = (parent hp ha b').world)
    (ht : (parent hp ha b).timeIndex = (parent hp ha b').timeIndex) :
    Disjoint (parent hp ha b).trajectories (parent hp ha b').trajectories := by
  exact ha.2.2.2.2.2.2.1 b b' hne hw (congrArg Fin.val ht)


end Native
end Submission.Lib.K4PotentialAtlasUpgrade.CoherentNativeAtlas

namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentArmSoundness
open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas.Narrowing
theorem velocity_bound_of_valid {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Ev} (p : StripParent W T)
    (hp : p.Valid N M D κ depth B E) {l : Ln} (hl : l ∈ p.trajectories) :
    ‖packetVelocity (((2 : ℝ) ^ T)⁻¹) p.frame p.velocity l‖ ≤ 2 * κ := by
  have hv := Submission.Lib.K4XInterface.gchart_velocity hp hl
  unfold packetVelocity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ T)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((2 : ℝ) ^ T)⁻¹)).trans_eq
    (by field_simp)


end Submission.Lib.K4PotentialAtlasUpgrade.CoherentArmSoundness

namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentReferenceCapacity
open Set MeasureTheory Quadratic
open Submission.Lib.K4PotentialStripAtlas.Narrowing
section Path

variable {W m Mp Dp : ℕ} {p : Quadratic.OriginalPath W}
    {N L κ₁ δ₀ σ : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Geometry N Mp Dp B E)

def originalParent (b : Fin p.C) : StripParent W (p.T (p.lev b)) where
  world := p.world b
  timeIndex := ⟨p.bin b, hp.label_bin b⟩
  center := p.center b
  velocity := p.velocity b
  frame := p.frame b
  test := p.test b
  trajectories := p.assigned b
  incidences := p.counted b

theorem originalParent_valid (b : Fin p.C) :
    (originalParent hp b).Valid N Mp Dp p.κ (p.r (p.lev b)) B E := hp.chart b


end Path
end Submission.Lib.K4PotentialAtlasUpgrade.CoherentReferenceCapacity
